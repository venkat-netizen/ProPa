
import Functional.Effectful.Shell.Monad
import Std.Data.HashMap

structure State where
  dir : System.FilePath
  vars : Std.HashMap String System.FilePath := {}
  backward : List System.FilePath := []
  forward : List System.FilePath := []
deriving Repr

inductive Error where
  | commandFormat (msg : String)
  | commandExecution (msg : String)
  | exit
deriving Repr

abbrev M := StateT State (ExceptT Error IO)

instance : DirectoryEffects M where
  homeDir := do
    let home ← IO.currentDir
    return home
  getCurrentDir := do
    let st ← get
    return st.dir
  changeDir dir := do
    let st ← get
    set { st with
      dir := dir
      backward := st.dir :: st.backward
      forward := [] }

instance : HistoryEffects M where
  changeDirBack := do
    let st ← get
    match st.backward with
    | [] => return none
    | dir :: rest => do
      set { st with
        dir := dir
        backward := rest
        forward := st.dir :: st.forward }
      return some dir
  changeDirForward := do
    let st ← get
    match st.forward with
    | [] => return none
    | dir :: rest => do
      set { st with
        dir := dir
        forward := rest
        backward := st.dir :: st.backward }
      return some dir

instance : VariableEffects M where
  getVar name := do
    let st ← get
    return st.vars[name]?
  setVar name path := do
    let st ← get
    set { st with vars := st.vars.insert name path }

instance : ErrorEffects M where
  throwCommandFormat msg := throw (Error.commandFormat msg)
  handleCommandFormatError f handler := do
    tryCatch f
      (fun err => match err with
        | Error.commandFormat msg => handler msg
        | otherErr => throw otherErr)
  throwCommandExecution msg := throw (Error.commandExecution msg)
  handleCommandExecutionError f handler := do
    tryCatch f
      (fun err => match err with
        | Error.commandExecution msg => handler msg
        | otherErr => throw otherErr)
  throwExit := throw Error.exit
  handleExit f handler := do
    tryCatch f
      (fun err => match err with
        | Error.exit => handler ()
        | otherErr => throw otherErr)

instance : LiftIO M where
  liftIO io := io
