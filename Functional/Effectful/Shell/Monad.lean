
/- ## Monadic Design -/

/-
  Rather than using specific monads like `IO` or `State`, we can design
  our own monadic interfaces. This separates the specification of the effects
  we want to use from their implementation.

  In this section, we will implement our own command-line shell. We will define a
  monadic interface for the effects we need. The implementation of the shell will
  only use these monadic interfaces; the specific monad used can be swapped out.
-/

class DirectoryEffects (m : Type → Type) where
  homeDir : m System.FilePath
  getCurrentDir : m System.FilePath
  changeDir : System.FilePath → m Unit

class HistoryEffects (m : Type → Type) where
  changeDirBack : m (Option System.FilePath)
  changeDirForward : m (Option System.FilePath)

class VariableEffects (m : Type → Type) where
  getVar : String → m (Option System.FilePath)
  setVar : String → System.FilePath → m Unit

class ErrorEffects (m : Type → Type) where
  throwCommandFormat : String → m α
  handleCommandFormatError : m α → (String → m α) → m α

  throwCommandExecution : String → m α
  handleCommandExecutionError : m α → (String → m α) → m α

  throwExit : m α
  handleExit : m α → (Unit → m α) → m α

class LiftIO (m : Type → Type) where
  liftIO : IO α → m α



variable {m : Type → Type}
  [Monad m]
  [ErrorEffects m]
  [LiftIO m]

open ErrorEffects LiftIO

def logErrors (f : m α) : m Unit := do
  handleCommandFormatError
    (handleCommandExecutionError
      (do let _ ← f; pure ())
      (fun msg => liftIO $ IO.println s!"Command execution error: {msg}")
    )
    (fun msg => liftIO $ IO.println s!"Invalid command format: {msg}")

def readStdInLine : m String := do
  let stdin ← liftIO IO.getStdin
  liftIO stdin.getLine
