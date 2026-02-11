import Functional.Effectful.Shell.Monad
import Functional.Effectful.Shell.Commands
import Functional.Effectful.Shell.Paths
import Functional.Effectful.Shell.Utilities


variable {m : Type → Type}
  [Monad m]
  [DirectoryEffects m]
  [VariableEffects m]
  [HistoryEffects m]
  [ErrorEffects m]
  [LiftIO m]

open DirectoryEffects VariableEffects HistoryEffects ErrorEffects LiftIO

def Command.execute (cmd : Command) : m Unit := do
  match cmd with
  | Command.cd none =>
    -- Change dir to the home directory
    let home ← homeDir
    changeDir home.toString

  | Command.cd (some path) =>
    -- Change dir to the specified path
    let abs ← resolvePath path
    changeDir abs

  | Command.exit =>
    -- Exit the shell
    throwExit

  | Command.ls =>
    -- List directory contents
    let dir ← getCurrentDir
    let entries ← liftIO dir.readDir
    let sortedEntries := entries.qsort (fun a b => a.fileName.toLower < b.fileName.toLower)
    for entry in sortedEntries do
      let data ← liftIO entry.path.metadata
      liftIO $ IO.println s!"{entry.fileName.padRight 30} {data.modified |>.fileDate |>.padRight 20} {data.byteSize / 1024} KB"

  | Command.letPath name path =>
    let abs ← match path with
    | some path => resolvePath path
    | none => getCurrentDir
    liftIO $ IO.println s!"  {name} = {abs}"
    setVar name abs

  | Command.freshTmp name =>
    -- Create a temporary directory and assign it to a variable
    let tmp ← liftIO IO.FS.createTempDir
    liftIO $ IO.println s!"  {name} = {tmp}"
    setVar name tmp

  | Command.back =>
    let dir ← changeDirBack
    if dir.isNone then
      throwCommandExecution "No previous directory in history"
    -- else do nothing

  | Command.forward =>
    let dir ← changeDirForward
    if dir.isNone then
      throwCommandExecution "No forward directory in history"
    -- else do nothing

  | Command.pwd =>
    let dir ← getCurrentDir
    liftIO $ IO.println dir

  | Command.find regexp =>
    let paths ← findFilesRecursive (fun p => regexp.find p.toString |>.isSome)
    for p in paths do
      liftIO $ IO.println p

  | Command.largest n =>
    let paths ← findFilesRecursive (fun _ => true)
    let sorted ← sortPathsBySize paths
    let largest := sorted.take n
    for p in largest do
      let data ← liftIO p.metadata
      liftIO $ IO.println s!"{p} - {data.byteSize / 1024} KB"
