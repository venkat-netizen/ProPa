
/- # Effectful Functional Programming -/

/-
  One of the key advantages of functional programming is the ability to
  separate pure code from effectful code. Pure code is easier to write,
  understand, test, and reason about. Effectful code, on the other hand,
  is necessary to interact with the outside world, such as reading from
  files, printing to the console, or making network requests. Hence, it
  is clear that we need to handle effects in our programs.

  Pure functional programming languages (such as Haskell and Lean) provide
  constructs to handle effects in a controlled manner. That is, effects
  are not allowed to occur anywhere in the code, but only in specific
  places. Otherwise, it would be impossible to say where the effectful code
  begins or ends; all code would be effectful. Therefore, if we want to
  retain the benefits of pure functional programming, we need to isolate
  effectful code from pure code.

  Why is this important? Because it allows us to read/write/reason about our
  code more easily. We can focus on the pure parts of our code without worrying
  about the effects. We can also test our pure code more easily, as there are no
  interactions to consider (e.g., we can use property-based testing). All of this
  is due to equational reasoning: since pure functions always produce the same
  output for the same input, we can replace a function call with its result without
  changing the behavior of the program. This is not true for effectful code, as the
  same function call may produce different results depending on the state of the
  world (e.g., reading from a file may yield different contents if the file has
  changed). By isolating effectful code, we can still use equational reasoning for
  the pure parts of our code.

  In this module, we will explore how express effectful computations in Lean,
  we will look behind the scenes to see how effects are implemented using
  monads, and we will explore how to compose monads to combine multiple effects.
-/

/- ## Hello World -/

/-
  Hello world is the traditional first program in any programming language, even
  though it is by far not the simplest program one can write. The reason is that it
  involves some form of output, which is an effectful operation. In Lean, we can
  write a hello world program as follows:
-/

def greet (name : String) : IO Unit :=
  IO.println s!"Hello {name}!"

def helloWorld := do
  IO.println "What is your name?"
  let stdin ← IO.getStdin
  let line ← stdin.getLine
  let name := line.trimAscii.toString
  greet name

/-
  Here we see a number of novel programming features.
  1. The `do` notation allows us to sequence effectful operations.
     Each line in a `do` block represents an effectful operation.
     The above example first prints, then fetches the `stdin` handle,
     then reads a line from `stdin`, then trims the line, and finally
     prints a greeting.
  2. The results of effectul operations can be bound to names using the
     `let x ← op` operator. This is similar to `let x ← fun`, but for
     effectful operations. Note how `stdin` and `line` are bound to the results
     of the effectful operations `IO.getStdin` and `stdin.getLine` using `←`,
     whereas `name` is bound to the result of a pure operation `line.trimAscii`
     using `:=`.
  3. The result of the entire `do` block is given by the last effectful operation.
     In this case, the result of `helloWorld` is the result of the final
     `IO.println` operation, which yields a value of type `Unit`.

  We can use `do` notation to write imperative-style programs. When developing
  effectul functional programs, we try to keep the effectful parts small and
  rely on pure functions as much as possible.

  How does Lean make sure pure code and effectful code are separated? The key
  idea is that effectful operations have types that indicate they are effectful.
-/

#check helloWorld

/-
  The type of `helloWorld` is `IO Unit`. The `IO` type constructor indicates
  that this is an effectful computation that, when executed, will perform
  some effects and yield a value of type `Unit`. Pure functions, on the other
  hand, have types that do not involve `IO`. For example, the function
  `String.trimAscii` has type `String → String`, which is a pure function.
  In contrast, `IO.println` has type `String → IO Unit`, which indicates that
  it is an effectful operation that takes a `String` and returns an `IO Unit`.
-/

#check IO.println

/-
  The Lean runtime system knows how to execute `IO` computations. When we run
  an `IO` computation, the runtime system performs the effects and yields
  the result. This way, we can keep pure code and effectful code separate,
  while still being able to write effectful programs. In particular, a type
  `String → String` guarantees that the function is pure and has no side effects;
  any side-effect would be explicit in the type.

  Before we look behind the scene to understand how `do` blocks work, let us
  extend our program to accept command-line arguments.
-/

/- ## Command-Line Arguments -/

/-
  We want to extend our `helloWorld` program to accept a command-line argument
  `--name=<name>`, which specifies the name to greet. If the argument is
  not provided, we fall back to the interactive prompt.

  Let us first write some pure data types and functions to represent
  command-line arguments.
-/

inductive Argument
| flag (name : String)
| var (name value : String)
deriving Repr

/- Tests if an argument is a variable argument with the given name -/
def Argument.isVar (arg : Argument) (name : String) : Bool :=
  match arg with
  | Argument.var n _ => n == name
  | _ => false

/-
  Next, we need to parse command-line arguments. We will write a function
  `parseArgs` that takes a list of strings (the command-line arguments)
  and returns a list of `Argument`s. For each argument string, we require
  that it starts with a dash (`-` or `--`), followed by the argument name,
  optionally followed by an equals sign (`=`) and the argument value. In
  EBNF, the syntax is as follows:

  ```
  argument ::= "-" name [ "=" value ] | "--" name [ "=" value ]
  ```

  Of course, during parsing, we need may encounter errors, such as an argument
  not starting with a dash, or an argument with an empty name. In many languages,
  we would use exceptions to signal errors. However, exceptions are side-effects:
  A function of type `String → Argument` must yield an `Argument` for every input
  string, and cannot throw an exception. We could return an `Option Argument`, but that
  would lose information about the error, and it is cumbersome to work with down the line.

  Instead, we will use the `Except` type operator to represent computations that may
  fail. Like `IO`, `Except` is a type constructor that indicates a computation with
  side-effects. Specifically, `Except E α` represents a computation that may either yield
  a value of type `α` (the success case) or fail with an error of type `E` (the failure case).
  Thus, a function of type `String → Except Error Argument` can either return an `Argument` or
  fail with an error of type `Error`.

  Lean provides syntactic support for computations that raise exceptions:
  - `return e` yields `e` without raising an exception.
  - `throw err` raises the exception `err` rather than returning regularly.
  - `let x ← comp` runs the computation `comp`, and if it returns regularly,
    binds the result to `x`; if it raises an exception, the entire computation
    raises the same exception (the exception is escalated).

  We use these constructs to implement argument parsing.
-/

inductive Error where
| argumentFormat (arg : String)
deriving Repr

/-
  Trims exactly 1 or 2 leading dashes from a command-line argument string
  and returns the trimmed name, or raises an Error if the argument does not
  start with a dash.
-/
def trimDash (arg : String) : Except Error String :=
  if arg.startsWith "--" then
    return arg.drop 2 |>.toString
  else if arg.startsWith "-" then
    return arg.drop 1 |>.toString
  else
    throw (Error.argumentFormat s!"{arg}, expected argument to start with '-' or '--'")

/-
  Parses a single command-line argument string into an `Argument`,
  or raises an `Error` if the argument is malformed.
-/
def parseArg (arg : String) : Except Error Argument := do
  -- First, trim the leading dashes
  let trimmed ← trimDash arg
  -- Only if trimDash succeeded, we continue parsing
  match trimmed.splitOn "=" with
  | [""] => throw (Error.argumentFormat s!"{trimmed}, got empty argument")
  | [name] => return Argument.flag name
  | [name, value] => return Argument.var name value
  | [] => throw (Error.argumentFormat s!"{trimmed}, got empty argument")
  | split => throw (Error.argumentFormat s!"{trimmed}, got too many '=': {split}")

/-
  Now we can implement `parseArgs`, which parses a list of argument strings
  into a list of `Argument` values, or raises an `Error` at the first ill-formed
  argument. This sounds like a job for `map`! Unfortunately, `map` only works for
  pure functions `f : α → β`, but not for `parseArg : String → Except Error Argument`.
  Indeed, `args.map parseArg` would have type `List (Except Error Argument)`, which is
  not what we want. Instead, we want to yield a single `Except Error (List Argument)`, which
  raises an error if any of the arguments is ill-formed, or returns the list of parsed arguments
  if all arguments are well-formed. We need a specialized version of `map` that works for functions
  that return `Except` values:
-/

def List.mapExcept (f : α → Except ε β) (xs : List α) : Except ε (List β) := do
  match xs with
  | [] => return []
  | x :: xs' =>
    let y ← f x
    let ys ← mapExcept f xs'
    return y :: ys

/-
  The key is that we use `let y ← f x` in `mapExcept`, which escalates any error
  raised by `f x`. Thus, if any argument fails to parse, the entire computation
  fails with the same error. Only if all arguments parse successfully, we return
  the list of parsed arguments.

  The standard library provides a more general version called `List.mapM`, which
  works for any effectful computation `f`, not just `Except`.
-/

def parseArgs (args : List String) : Except Error (List Argument) :=
  args.mapExcept parseArg

/-
  Finally, we can extend our `helloWorld` program to use command-line arguments.
  If the user provides a `--name=<name>` argument, we greet that name directly,
  otherwise we fall back to the interactive prompt.

  In the code of `main`, we use a trick: We pattern match on the result of `parseArgs`.
  This works because `Except` really is just an inductive type with two constructors:
  `Except.ok` for the success case, and `Except.error` for the failure case. The `return`
  and `throw` functions as well as the `do` notation are just syntactic sugar for
  constructing `Except` values. Through pattern matching, we can observe if an exception
  occurred and react accordingly.
-/

def main (args : List String) : IO Unit := do
  match parseArgs args with
  | Except.ok config =>
    match config.find? (·.isVar "name") with
    | some (Argument.var _ name) => greet name -- bypass the stdin prompt
    | _ => helloWorld
  | Except.error err =>
    IO.println s!"Error parsing arguments: {reprStr err}"
