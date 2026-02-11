
import Functional.Effectful.Shell.Monad

variable {m : Type → Type}
  [Monad m]
  [DirectoryEffects m]
  [VariableEffects m]
  [ErrorEffects m]
  [LiftIO m]

open DirectoryEffects VariableEffects ErrorEffects LiftIO

def assertPathExists (path : System.FilePath) : m Unit := do
  let ex ← liftIO path.pathExists
  if !ex then
    throwCommandExecution s!"Path does not exist: {path}"

def resolveRelativePath (dir : System.FilePath) (path : String) : m System.FilePath := do
  let rel := (dir / path).normalize
  assertPathExists rel
  return rel

def resolvePath (path : String) : m System.FilePath := do
  if path == "." then
    getCurrentDir
  else if path == ".." then
    let dir ← getCurrentDir
    match dir.parent with
    | some parent => return parent
    | none => throwCommandExecution s!"No parent directory for: {dir}"
  else if path.startsWith "$" then
    let var := path.drop 1 |>.takeWhile (· != '/') |>.toString
    match (← getVar var) with
    | some dir => resolveRelativePath dir (path.drop (var.length + 2) |>.toString)
    | none => throwCommandExecution s!"Undefined variable: {var} in {path}"
  else
    let abs := System.FilePath.mk path
    if abs.isAbsolute then
      assertPathExists abs
      return abs
    else
      let dir ← getCurrentDir
      resolveRelativePath dir path

partial def foldFileTree {α : Type} (dir : System.FilePath) (init : α) (f : System.FilePath → α → m α) : m α := do
  let mut acc := init
  let entries ← liftIO dir.readDir
  for entry in entries do
    acc ← f entry.path acc
    let isDir ← liftIO entry.path.isDir
    if isDir then
      acc ← foldFileTree entry.path acc f
  return acc

def findFilesRecursive (pred : System.FilePath → Bool) : m (List System.FilePath) := do
  let dir ← getCurrentDir
  foldFileTree dir [] (fun entry acc =>
    if pred entry then
      return entry :: acc
    else
      return acc
  )

def sortPathsBy (f : System.FilePath → m α) (le : α → α → Bool) (paths : List System.FilePath) : m (List System.FilePath) := do
  let paths' ← paths.mapM (fun p => return (p, ← f p))
  let sorted := paths'.mergeSort (fun (_, a1) (_, a2) => le a1 a2)
  return sorted.map (·.1)

def sortPathsBySize (paths : List System.FilePath) : m (List System.FilePath) :=
  sortPathsBy (fun p => return (← liftIO p.metadata).byteSize) (· ≥ ·) paths
