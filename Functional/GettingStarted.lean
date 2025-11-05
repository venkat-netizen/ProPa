/-  # Getting Started with Functional Programming in Lean -/

import Testing

/-
  New concept: #eval

  The `#eval` command allows us to evaluate expressions and see their results.
  This is useful for testing functions and understanding how they work.
-/

#eval 3 + 4
#eval "Hello, " ++ "world!"
#eval true && false


/-
  New concept: function definitions

  We can define functions using the `def` command.
  Functions declare parameters and return a value based on those parameters.
  Functions without parameters are simply constants, but use the same syntax.

  Here's two functions: a constant and an addition.
-/
def zero : Int := 0
def add (x y : Int) : Int := x + y

/- Function calls take arguments without parentheses. -/
#eval zero
#eval add 5 zero
#eval add 5 10

/-
  But of course we can use parentheses to nest expressions.
  Here's an example that calls `add` on the result of `2 * 3` and `4 * 5`.
-/
#eval add (2 * 3) (4 * 5)

/-
  You may be used to a different syntax for function calls.
  In Lean and many functional programming languages, function application is done by
  placing the function name before its arguments, separated by spaces.

  Indeed, parentheses around multiple values denote tuples. A tuple is a single value
  that groups multiple values together. For example, `(10, 20)` is a tuple of two integers.
  We cannot use a tuple as arguments to a function that expects two separate integers.
-/

-- uncomment to see the type error
-- #eval add (10, 20)
#eval add 10 20  -- correct usage


/-
  New concept: lists

  Lists are a fundamental data structure in functional programming.
  They are ordered collections of elements of the same type. We can
  create lists using square brackets and separate elements with commas.
  Here are some examples of lists.
-/

#eval [1, 2, 3, 4, 5]          -- List of integers
#eval ["apple", "banana", "cherry"]  -- List of strings
#eval [true, false, true]      -- List of booleans

/- List concatenation `++` appends one list to the other. -/
#eval [1, 2] ++ [3, 4, 5]
#eval ["hello", " "] ++ ["world", "!"]

/- List concatenation `++` requires both lists to have the same type. -/
-- uncomment to see the type error
-- #eval ["apple"] ++ [3, 4, 5]

/-
  New concept: pipes

  Pipes allow us to chain function calls in a readable way.
  The pipe operator `|>` takes the result of the expression on its left
  and passes it as the first argument to the function on its right.
  This is especially useful for chaining multiple function calls.

  In the following example, you can comment out any line (but the first)
  to explore the impact of each function call in the chain.
-/

#eval [1, 2, 3, 4, 5]
        |> List.map (fun x => x * 2)      -- Double each element
        |> List.filter (fun x => x > 5)   -- Keep elements greater than 5
        |> List.sum                       -- Sum the remaining elements

-- list form 0 until 20
#eval List.range 20
-- list form 10 until 100
#eval List.range' 10 90

/-
  New concept: natural numbers

  Natural numbers (`Nat`) are non-negative integers (0, 1, 2, ...).
  They are commonly used for counting and indexing. Therefore, Lean distinguishes
  between natural numbers and integers (`Int`), which can be negative.
-/

/-
  New concept: if then else

  Conditional expressions allow us to choose between two values based on a boolean condition.
  The syntax is `if <condition> then <value1> else <value2>`. Here's an example that computes
  the absolute value of an integer, yielding a natural number.
-/

def absolute (x : Int) : Nat :=
  if x < 0 then
    (-x).toNat
  else
    x.toNat

#eval absolute 42    -- 42
#eval absolute 0     -- 0
#eval absolute (-7)  -- 7

/-
  New concept: unit testing

  Unit tests allow us to verify that our functions behave as expected.
  Testing is crucial in functional programming just as in other programming paradigms.
  In Lean, we can use the `#assert` command to check that an expression evaluates
  to a specific value. If the assertion fails, Lean will raise an error.
-/

#assert (absolute 42) == 42
#assert (absolute 0) == 0
#assert (absolute (-7)) == 7

-- uncomment to see a failing test
-- #assert (absolute (-42)) == 24

/-
  New concept: pure functional programming

  In pure functional programming, functions do not have side effects. This means that
  a function's output depends only on its input parameters, and it does not modify any
  external state or perform actions like printing to the console or writing to a file.
  This leads to more predictable and easier-to-reason-about code.

  In functional programming, all programs are built from expressions, and every expression computes a value.
  Control flow constructs like `if then else` are also expressions, meaning that they must yield a value.
  This is different from imperative programming languages, where statements like `if (x > 0) { ... }`
  are common because they can have side effects without yielding a value. In contrast, an `if then else` expression
  in functional programming must always have both a then and an else branch to ensure that it produces a value
  regardless of the condition's outcome.

  Because every program is built from expressions only, functional programming languages are sometimes
  referred to as expression languages. This is in contrast to imperative programming languages, where
  programs usually consist of both expressions (yielding values) and statements (performing actions).
  One key advantage of expression languages is that they facilitate arbitrary nesting and composition
  of expressions, making it a powerful tool for software developers. Let us see a few examples.
-/

/- If then else expressions as function arguments -/
#eval add (if 100 / 99 == 0 then 10 else 20) (if 99 / 100 == 0 then 30 else 40)
/- If then else expression as condition of another conditional -/
#eval if (if true then false else true) then "yes" else "no"

/-
  To produce a string description for the sign and parity of an integer, we can use
  nested if then else expressions in the branches of other conditionals.
-/
def signAndParity1 (x : Int) : String :=
  if x < 0 then
    "negative " ++ if x % 2 == 0 then "even" else "odd"
  else if x == 0 then
    "zero " ++ if x % 2 == 0 then "even" else "odd"
  else
    "positive " ++ if x % 2 == 0 then "even" else "odd"

/-
  Of course, we should avoid the redundant parity check in the above function.
  We can extract the parity logic into a separate function. The extraction
  was straightforward because every part of the program is an expression:
  We replaced the `if then else` by a function call.
-/
def parityToString (x : Int) : String :=
  if x % 2 == 0 then "even" else "odd"
def signAndParity2 (x : Int) : String :=
  if x < 0 then
    "negative " ++ parityToString x
  else if x == 0 then
    "zero " ++ parityToString x
  else
    "positive " ++ parityToString x

/-
  New concept: variables and let bindings

  In functional programming, we can use `let` bindings to define local variables.
  A `let` binding introduces a new name for a value within a specific scope.
  This helps improve code readability and avoid redundant computations, without
  introducing a top-level definition.

  It is important to note that `let` bindings in functional programming are immutable.
  Once a variable is bound to a value, it cannot be changed. This immutability is a key aspect
  of functional programming, as it helps maintain referential transparency and makes reasoning
  about code behavior easier.  In contrast, imperative programming languages often allow mutable variables,
  which can lead to side effects and make code harder to understand.

  Here's an example using `let` bindings to improve the `signAndParity` function by defining
  local variables for the sign and parity strings.
-/

def signAndParity3 (x : Int) : String :=
  let sign :=
    if x < 0 then "negative"
    else if x == 0 then "zero"
    else "positive"
  let parity := parityToString x
  sign ++ " " ++ parity

/-
  Let bindings can also be used to avoid redundant computations.
  In the following example, we compute `3 * 7` only once and reuse the result.
  Note that semi-colons `;` can be used to separate a `let` binding from its usage when
  the binding and usage are on the same line.
-/
#eval let a := 3 * 7; add a a
#eval add 10 (let b := 10 + 20; let c := b * b; c)

/-
  Summary:

  - We learned how to define and call functions.
  - We explored lists and their operations.
  - We used pipes to chain function calls.
  - We worked with natural numbers and conditional expressions.
  - We wrote unit tests to verify our functions.
  - We discussed pure functional programming and expression languages.
  - We explored the use of `let` bindings for improved code readability and reduced redundancy.

  These concepts form the foundation of functional programming in Lean.
  As we progress, we will build upon these basics to explore more advanced topics.

  Next, we will dive into data modeling, please go to `Functional/Employee/Data.lean`.
-/
