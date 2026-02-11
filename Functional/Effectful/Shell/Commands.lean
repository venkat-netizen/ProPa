
import Functional.Effectful.Shell.Monad
import Regex

variable {m : Type → Type}
  [Monad m]
  [ErrorEffects m]

open ErrorEffects LiftIO

inductive Command where
  | cd (path : Option String)
  | exit
  | ls
  | letPath (name : String) (path : Option String)
  | freshTmp (name : String)
  | back
  | forward
  | pwd
  | find (regexp : Regex)
  | largest (n : Nat)

def parseCommand (input : String) : m Command := do
  let parts := input.trimAscii.toString.splitOn
  match parts with
  | ["cd"]            => return Command.cd none
  | ["cd", path]     => return Command.cd (some path)
  | ["exit"]         => return Command.exit
  | ["ls"]           => return Command.ls
  | ["let", name, "=", path] => return Command.letPath name (some path)
  | ["let", name] => return Command.letPath name none
  | ["fresh", name] => return Command.freshTmp name
  | ["back"]         => return Command.back
  | ["forward"]      => return Command.forward
  | ["pwd"]          => return Command.pwd
  | ["find", regStr] =>
    match Regex.parse regStr with
    | Except.error msg => throwCommandFormat s!"Invalid regular expression: {msg}"
    | Except.ok regexp => return Command.find regexp
  | ["largest", nStr] =>
    match nStr.toNat? with
    | some n => return Command.largest n
    | none   => throwCommandFormat s!"Invalid number: {input}"
  | _                => throwCommandFormat s!"Unknown command: {input}"
