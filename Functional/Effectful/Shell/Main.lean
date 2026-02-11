
import Functional.Effectful.Shell.Monad
import Functional.Effectful.Shell.MonadImpl
import Functional.Effectful.Shell.Execute

variable {m : Type → Type}
  [Monad m]
  [DirectoryEffects m]
  [VariableEffects m]
  [HistoryEffects m]
  [ErrorEffects m]
  [LiftIO m]

open DirectoryEffects LiftIO

partial def run' : m Unit := do
  let dir ← getCurrentDir
  liftIO $ IO.print s!"Functional.Effectful.Shell>>> {dir} % "
  let commandStr ← readStdInLine
  logErrors
    (do
      let cmd ← parseCommand commandStr
      cmd.execute)
  run'

def run : M Unit :=
  run' (m := M)

def main : IO Unit := do
  let dir ← IO.currentDir
  let st : State := { dir := dir }
  let a ← run st
  IO.println s!"Bye bye. {reprStr a}"
