/- # The Lambda Caluclus -/

import Testing

namespace LambdaCalculus

/-
  The lambda calculus is a formal system for expressing computation based
  on function abstraction and application. It serves as the theoretical
  foundation for functional programming languages. You can think of it as
  a minimalist programming language where everything is a function and all
  computation is performed by applying functions to arguments.

  The syntax of the simple lambda calculus is puristic:

  ```
  expr ::= x               (variables)
         | λ x. expr       (function abstraction)
         | expr expr       (function application)
  ```

  There are only three constructs:
   - Variable references: `x`, `y`, `z`, etc.
   - Function abstraction: `λ x. expr` defines a function with parameter `x` and body `expr`.
   - Function application: `expr1 expr2` applies the function represented by `expr1` to the argument `expr2`.

  The core operation in the lambda calculus is function application, which
  is defined by the process of substitution. When a function is applied to
  an argument, the parameter in the function's body is replaced with the
  argument expression. This process is known as beta reduction. Formally:

  ```
  (λ x. expr) arg  -->  expr[x := arg]
  ```

  Beta reduction states that applying a lambda function to an argument
  results in the body of the function to be executed after substituting the
  argument for the parameter. Here, `expr[x := arg]` denotes the substitution
  of `arg` for all free occurrences of `x` in `expr`.

  For further reading, I recommend Chapter 5 "The Untyped Lambda-Calculus" of
  "Types and Programming Languages" by Benjamin C. Pierce.
-/

/-
  From https://en.wikipedia.org/wiki/Alonzo_Church:

      Alonzo Church (June 14, 1903 – August 11, 1995) was an American computer scientist,
      mathematician, logician, and philosopher who made major contributions to mathematical
      logic and the foundations of theoretical computer science He is best known for the
      lambda calculus, the Church–Turing thesis, proving the unsolvability of the
      Entscheidungsproblem ("decision problem"), the Frege–Church ontology, and the
      Church–Rosser theorem. Alongside his doctoral student Alan Turing, Church is considered
      one of the founders of computer science.

      The lambda calculus emerged in his 1936 paper showing the unsolvability of the Entscheidungsproblem.
      This result preceded Alan Turing's work on the halting problem, which also demonstrated the existence
      of a problem unsolvable by mechanical means. Upon hearing of Church's work, Turing enrolled at
      Princeton later that year under Church for a Ph.D. Church and Turing then showed that the
      **lambda calculus and the Turing machine used in Turing's halting problem were equivalent in capabilities**,
      and subsequently demonstrated a variety of alternative "mechanical processes for computation." This
      resulted in the Church–Turing thesis.

  It is quite remarkable that two completely different formal systems
  (lambda calculus and Turing machines) were shown to be equivalent in
  their computational capabilities. This equivalence forms the basis of
  our modern understanding of computation and computability. As computer
  scientists, we can choose to think in terms of functions (lambda calculus)
  or state machines (Turing machines) depending on the context, knowing that
  both models are fundamentally capable of expressing the same computations.

  This equivalence also underpins the design of programming languages,
  where functional programming languages draw heavily from lambda calculus
  concepts, while imperative languages often align more closely with the
  state machine model. Understanding both perspectives enriches our
  comprehension of computation and informs the development of more robust
  and expressive programming paradigms.

  The equivalence between lambda calculus and Turing machines hinges on the ability to
  represent computation in both systems. If we can represent functions over natural numbers
  in the lambda calculus, then it must be Turing-complete! In the following, we will
  demonstrate that it is indeed possible to represent natural numbers and arithmetic operations
  using lambda expressions.
-/


/- ## Programming with the Lambda Calculus -/

/- We can represent programs of lambda calculus in Lean as follows: -/

inductive Expr where
| var (name : String)
| lambda (name : String) (body : Expr)
| apply (func : Expr) (arg : Expr)
deriving BEq, Repr, Inhabited

/- The identity function `λ x. x` -/
def idExpr : Expr :=
  Expr.lambda "x" (Expr.var "x")

/- A function that takes two arguments and returns the first one:
   `λ x. λ y. x` -/
def firstExpr : Expr :=
  Expr.lambda "x" (Expr.lambda "y" (Expr.var "x"))

/- Function composition: `λ f. λ g. λ x. f (g x)` -/
def composeExpr : Expr :=
  Expr.lambda "f" (Expr.lambda "g" (Expr.lambda "x"
    (Expr.apply (Expr.var "f") (Expr.apply (Expr.var "g") (Expr.var "x")))))

/-
  As these examples show, it is quite unwieldy to write programs using
  the abstract syntax of the lambda calculus, rather than a concrete syntax.
  Since Lean includes lambda abstractions and applications natively, we can
  write lambda calculus programs directly in Lean using the Lean syntax.
 -/

/- The identity function using `fun` for `λ` -/
def id : α → α := fun x => x

/- The first function using a single `λ` symbol with multiple parameters. -/
def first : α → β → α := λ x y => x

/- The compose function using `def` parameters for `f` and `g`. -/
def compose (f : β → γ) (g : α → β) : α → γ :=
  fun x => f (g x)



/- ## Church encoding of Booleans -/

/-
  In the lambda calculus, we can (and have to) encode data using functions.
  These encodings are known as Church encodings, named after Alonzo Church.
  The general idea is to represent a data type through its fold function.

  We start with the Church encoding of Booleans. The Boolean type has two
  constructors `true : Bool` and `false : Bool`. The fold function for
  Booleans is:
 -/

def Bool.fold (ftrue : β) (ffalse : β) (b : Bool) : β :=
  match b with
  | true => ftrue
  | false => ffalse

-- true.fold :: β → β → β
-- false.fold :: β → β → β


/-
  Now, we want to use this fold function to represent Boolean values directly.
  A Church-encoded Boolean is a function that takes two arguments (the
  results for `true` and `false`) and returns one of them based on its
  value. Thus, we can define Church-encoded Booleans as follows:
-/

def Bool := ∀ {β}, β → β → β

def true : Bool := fun ftrue _ => ftrue
def false : Bool := fun _ ffalse => ffalse


#eval true "It's true!" "It's false!"   -- "It's true!"
#eval false "It's true!" "It's false!"  -- "It's false!"

/-
  Note that we only needed lambdas, applications, and variables to define the
  Boolean values. (We used strings for testing purposes only.)

  We can also define Boolean operations for Church-encoded Booleans,
  again only using features of the lambda calculus.
-/
def not (b : Bool) : Bool :=
  fun ftrue ffalse => b ffalse ftrue

/-
  not true
  = not (λ ftrue ffalse => ftrue)
  = λ ftrue ffalse => (λ ftrue ffalse => ftrue) ffalse ftrue
  = λ ftrue ffalse => ffalse
  = false
-/

def and (b1 b2 : Bool) : Bool :=
  fun ftrue ffalse => b1 (b2 ftrue ffalse) ffalse
def or (b1 b2 : Bool) : Bool :=
  fun ftrue ffalse => b1 ftrue (b2 ftrue ffalse)

#assert (not true "T" "F") == "F"
#assert (not false "T" "F") == "T"

#assert (and true true "T" "F") == "T"
#assert (and true false "T" "F") == "F"
#assert (and false true "T" "F") == "F"
#assert (and false false "T" "F") == "F"

#assert (or true true "T" "F") == "T"
#assert (or true false "T" "F") == "T"
#assert (or false true "T" "F") == "T"
#assert (or false false "T" "F") == "F"


/- ## Church encoding of natural numbers -/

/-
  Just as we encoded Booleans, we can encode natural numbers in the lambda calculus.
  Church numerals are a way to represent natural numbers using functions.
  A Church numeral is a higher-order function that takes two arguments:
  a successor function and a base case. The idea is to represent the number
  `n` as a function that applies the successor function `n` times to the base case.
-/

def Nat := ∀ {β}, β → (β → β) → β

def zero: Nat := λ fzero fsucc => fzero
def succ (n : Nat) : Nat := λ fzero fsucc => fsucc (n fzero fsucc)

def one : Nat := succ zero
def two : Nat := succ (succ zero)
def three : Nat := succ (succ (succ zero))

def toNat (n : Nat) : _root_.Nat :=
  n 0 (λ x => x + 1)

#assert (toNat zero) == 0
#assert (toNat one) == 1
#assert (toNat two) == 2
#assert (toNat three) == 3

/- We can also define basic arithmetic operations for Church numerals. -/
def add (m n : Nat) : Nat :=
  λ fzero fsucc =>
    m (n fzero fsucc) (fun x => fsucc x)

/-
  add zero one
  = add (λ fzero fsucc => fzero)
        ((λ fzero fsucc => fsucc (n fzero fsucc)) (λ fzero fsucc => fzero))
  = add (λ fzero fsucc => fzero)
        (λ fzero fsucc => fsucc fzero)
  = λ fzero fsucc =>
    (λ fzero fsucc => fzero) ((λ fzero fsucc => fsucc fzero) fzero fsucc)
                             (λ x => fsucc x)
  = λ fzero fsucc =>
    fsucc fzero

  add one zero =
  = add ((λ fzero fsucc => fsucc ((λ fzero fsucc => fzero) fzero fsucc)))
        (λ fzero fsucc => fzero)
  = add (λ fzero fsucc => fsucc fzero)
        (λ fzero fsucc => fzero)
  = λ fzero fsucc =>
    (λ fzero fsucc => fsucc fzero) ((λ fzero fsucc => fzero) fzero fsucc)
                                   (λ x => fsucc x)
  = λ fzero fsucc =>
    (λ x => fsucc x) ((λ fzero fsucc => fzero) fzero fsucc)
  = λ fzero fsucc =>
    fsucc fzero
-/

def mul (m n : Nat) : Nat :=
  fun z s => m z (λ pred => n pred s)

#assert (toNat (add one three)) == 4
#assert (toNat (add two three)) == 5

#assert (toNat (mul one three)) == 3
#assert (toNat (mul two three)) == 6

end LambdaCalculus
