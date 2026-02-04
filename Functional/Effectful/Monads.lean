
import Testing


/- ## Monads -/

namespace Monads

/-
  We used `do` notation in the previous sections to sequence effectful computations.
  For example, when we had multiple `IO` actions to perform in sequence, we wrote:

  ```lean
  do
    IO.println "Enter two lines:"
    let line1 ← IO.getLine
    let line2 ← IO.getLine
    return (line1 ++ line2)
  ```

  But we also used `do` notation for other computations with exceptions, such as:

  ```lean
  do
    let trimmed ← trimDash arg
    let arg ← parseArg trimmed
    if arg.isValid then
      return arg
    else
      throw (ArgError.invalidArgument arg)
  ```

  What may be quite surprising is that both of these examples use the same `do` notation,
  even though one is for `IO` actions and the other is for exception handling. Indeed,
  `do` notation is a general mechanism in Lean that works for many different kinds of
  effectful computations, even for user-defined effects that are not part of the standard
  library. How is that possible?

  The answer is that `do` notation is built on top of a general abstraction called
  *monads*. Monads provide a uniform interface for sequencing computations that may
  involve effects, such as state changes, exceptions, or input/output. Both `IO`
  actions and exception handling can be modeled as monads, which is why we can use
  the same `do` notation for both.

  A monad is a type operator `m : Type → Type` together with two operations:
  - `pure : α → m α`, which takes a value of type `α` and lifts it into the monadic
    context `m α`. That is, any pure computation yielding a value of type `α` can be
    treated as a monadic computation in `m α`.
  - `bind : m α → (α → m β) → m β`, often written as `>>=`, which takes a monadic
    computation of type `m α` and a function that maps values of type `α` to monadic
    computations of type `m β`, and sequences them to produce a new monadic computation
    of type `m β`. This operation allows us to chain effectful computations: `bind` runs
    the computation `m α`, extracts its result of type `α`, and feeds it into the function
    `α → m β` to produce the next computation.
    The infix syntax for bind `>>=` is predefined in Lean's standard library.
-/

class MyMonad (m : Type → Type) where
  pure : α → m α
  bind : m α → (α → m β) → m β

/-
  IO is a type operator that implements the `Monad` interface.
-/
#check IO
#check (inferInstance : Monad IO)

/-
  Since `IO` is a `Monad`, we can use do notation to sequence `IO` computations:
-/

def echoTwiceDo : IO Unit := do
  let stdin ← IO.getStdin
  IO.println "First lines:"
  let line1 ← stdin.getLine
  IO.println "Second lines:"
  let line2 ← stdin.getLine
  IO.println (line1 ++ line2)

/-
  However, `do` notation is nothing but syntactic sugar for chaining together calls to `bind`
  (written as `>>=` infix). The above `echoTwiceDo` function can be rewritten without
  `do` notation as follows:
-/

def echoTwice : IO Unit :=
  IO.getStdin >>= (fun stdin =>
  IO.println "First lines:" >>= (fun _ =>
  stdin.getLine >>= (fun line1 =>
  IO.println "Second lines:" >>= (fun _ =>
  stdin.getLine >>= (fun line2 =>
  IO.println (line1 ++ line2))))))



/-
  In general, do notation is just syntactic sugar for chaining together calls to `bind`
  and `pure`. For any do block of the form:

  ```lean
  do
    let x1 ← m1
    let x2 ← m2
    ...
    let xn ← mn
    pure e
  ```

  It is equivalent to:

  ```lean
  m1 >>= (fun x1 =>
  m2 >>= (fun x2 =>
  ...
  mn >>= (fun xn =>
  pure e)))
  ```

  Note that actions whose result we don't require like `IO.println "First lines:"` above
  are equivalent to `let _ ← IO.println "First lines:"`. The desugaring for `do` notation
  handles this case automatically.
-/


/- ## The Except Monad  -/

/-
  We saw before that `Except` is just an inductive type with two constructors:
  `Except.ok value` for successful computations and `Except.error err` for computations
  that raise an exception:
-/

inductive Except (ε α : Type) where
  | ok (value : α)
  | error (err : ε)
deriving BEq, Repr

/-
  Let us define the `Except` monad by implementing the `pure` and `bind` operations.
  In Lean, we can define monad instances directly, although sometimes you will find
  definitions of smaller type classes like `Pure` and `Bind`, from which `Monad` is
  composed.
-/

instance : Monad (Except ε) where
  pure x := Except.ok x
  bind x f := match x with
    | Except.ok v => f v
    | Except.error err => Except.error err

/-
  Any pure computation can be treated as a successful computation in the `Except` monad
  using `pure`. The `bind` operation sequences two computations, propagating errors if
  they occur. If the first computation `x` is successful (i.e., `Except.ok v`), it
  extracts the value `v` and feeds it into the function `f` to produce the next computation.
  If `x` is an error (i.e., `Except.error err`), it propagates the error without
  executing `f`.

  Let us see how we can use the `Except` monad to parse and add two integers given as strings.
  Since the parsing of an integer may fail, we will use the `Except String Int` type to represent
  computations that may either yield an `Int` or raise a `String` error message. In particular,
  the second integer will only be parsed if the first integer was parsed successfully. And the two
  parsed integers will only be added if both parsing operations succeeded.
-/

def parseInt (s : String) : Except String Int :=
  match s.toInt? with
  | some n => Except.ok n
  | none => Except.error s!"Invalid integer: {s}"

def parseAndAdd_nomonad (s1 s2 : String) : Except String Int :=
  match parseInt s1 with
  | Except.ok n1 =>
    match parseInt s2 with
    | Except.ok n2 => Except.ok (n1 + n2)
    | Except.error err2 => Except.error err2
  | Except.error err1 => Except.error err1

def parseAndAdd (s1 s2 : String) : Except String Int := do
  let n1 ← parseInt s1
  let n2 ← parseInt s2
  return n1 + n2

#assert (parseAndAdd "10" "20") == Except.ok 30
#assert (parseAndAdd "xyz" "20") == Except.error "Invalid integer: xyz"
#assert (parseAndAdd "10" "abc") == Except.error "Invalid integer: abc"

/-
  We can also define generic operations for working with the `Except` monad, such as
  `throw`, which raises an exception, and `handle` to handle and eliminate exceptions.
-/

def throw {ε α : Type} (err : ε) : Except ε α :=
  Except.error err

def handle {ε α : Type} (comp : Except ε α) (handler : ε → α) : α :=
  match comp with
  | Except.ok v => v
  | Except.error err => handler err

def parseFloat (bits : UInt64) : Except UInt64 Float :=
  let f := Float.ofBits bits
  if f.isNaN || f.isInf then
    throw bits -- throws the invalid bits to be handled later
  else
    return f

def parseAndMultiply (b1 b2 : UInt64) : Float :=
  handle (
    do
      let f1 ← parseFloat b1
      let f2 ← parseFloat b2
      return f1 * f2
  ) (fun invalidBits =>
    Float.ofBits (invalidBits - invalidBits) -- yields positive or negative zero
  )

#eval parseAndMultiply 0x400921FB54442D18 0x4005BF0A8B145769  -- approx. π * 2.718
#eval parseAndMultiply 0x7FF8000000000000 0x4005BF0A8B145769  -- NaN input handled
#eval parseAndMultiply 0x8FF8000000000000 0x4005BF0A8B145769  -- NaN input handled


/- ## The Option Monad -/

/-
  Option is another type that can be given a monadic structure.
  It represents computations that may either yield a value of type `α` (represented
  by `some value`) or fail to yield a value (represented by `none`). It is very similar
  to the `Except` monad, but it does not provide an error value when a computation fails.
-/

instance : Monad Option where
  pure x := some x
  bind x f := match x with
    | some v => f v
    | none => none

/- Using the Option Monad -/
def safeDiv (a b : Int) : Option Int :=
  if b = 0 then none else some (a / b)

def compute (x y z : Int) : Option Int := do
  let a ← safeDiv x y
  let b ← safeDiv y z
  return a + b

#eval compute 10 2 5    -- some 7
#eval compute 10 0 5    -- none
#eval compute 10 2 0    -- none

/- A generic helper function for the option monad: -/
def orElse {α : Type} (comp : Option α) (fallback : α) : α :=
  match comp with
  | some v => v
  | none => fallback

def compute' (x y z : Int) : Int :=
  let a := orElse (safeDiv x y) 0
  let b := orElse (safeDiv y z) 0
  a + b

/- ## The List Monad -/

/-
  The List type can also be given a monadic structure. It represents computations
  that may yield multiple results. The `pure` operation creates a list with a single
  element, while the `bind` operation applies a function to each element of the list
  and concatenates the resulting lists. That is, `bind` operation behaves much like
  a foreach loop that collects all results into a single list.
-/

instance : Monad List where
  pure x := [x]
  bind xs f := xs.flatMap f

/- Using the List Monad -/

def pairs (xs : List α) (ys : List β) : List (α × β) := do
  let a ← xs
  let b ← ys
  return (a, b)

#eval pairs [1, 2, 3] ["a", "b"]

/-
  We can also define the `Alternative` instance for lists, which provides
  operations for failure and choice.
-/

instance : Alternative List where
  failure := []
  orElse xs ys := xs ++ ys ()
  seq fs xs := do
    let f ← fs
    let x ← xs ()
    return (f x)

/-
  With this instance, we can use `guard` to filter results based on a predicate.
  This essentially allows us to express list comprehensions using `do` notation:
-/

def coprimeProducts (n : Nat) : List Nat := do
  let x ← List.range' 2 n
  let y ← List.range' x (n - x)
  guard (y > x)
  guard (Int.gcd x y == 1)  -- keep only even numbers
  return x * y

#eval coprimeProducts 10 |>.mergeSort



/- ## The Reader Monad -/

/-
  The Reader monad represents computations that depend on shared information.
  The shared information is called the "environment" and is passed implicitly
  to all computations. Technically, the Reader monad is defined as a type operator
  that takes two type parameters: the type of the environment `ρ` and the type of
  the result `α`. A value of type `Reader ρ α` is a function that takes an environment
  of type `ρ` and produces a result of type `α`.
-/

structure Reader (ρ α : Type) where
  run : ρ → α

/-
  The `pure` operation creates a Reader that ignores the environment and always
  returns the given value. The `bind` operation sequences two Reader computations,
  passing the same environment to both.
-/

instance : Monad (Reader ρ) where
  pure x := ⟨fun _ => x⟩
  bind f1 f2 := ⟨fun env =>
    let v := f1.run env
    f2 v |>.run env
  ⟩

/-
  We define two helper functions for working with the Reader monad:
  - `read` retrieves the current environment.
  - `withReader` allows us to modify the environment for a specific computation.
-/

def read : Reader ρ ρ :=
  ⟨fun env => env⟩

def withReader {α : Type} (f : ρ → ρ) (comp : Reader ρ α) : Reader ρ α :=
  ⟨fun env => comp.run (f env)⟩

/- Using the Reader Monad -/

/-
  Suppose we have a session ID that we want to pass implicitly to various
  computations that send requests to a server. We can use the Reader monad
  to model this scenario.
-/

abbrev SessionID := String

def sendRequest (req : String) : Reader SessionID String := do
  let id ← read
  return s!"Sending request '{req}' with session ID '{id}'."

def asAnonymous (f : Reader SessionID α) : Reader SessionID α := do
  withReader (fun _ => "") f

def mixedRequests : Reader SessionID String := do
  let resp1 ← sendRequest "GET /data"
  let resp2 ← asAnonymous (sendRequest "POST /update")
  let resp3 ← sendRequest "DELETE /data"
  return resp1 ++ "\n" ++ resp2 ++ "\n" ++ resp3

#eval IO.println $ mixedRequests.run "session_12345"



/- ## The State Monad -/

/-
  The State monad represents computations that interact with mutable state.
  Each computation can read and modify the state, and subsequent computations
  see the updated state.

  Technically, the State monad is defined as a type operator that takes two type
  parameters: the type of the state `σ` and the type of the result `α`. A value
  of type `State σ α` is a function that takes an initial state of type `σ` and
  produces a pair consisting of a result of type `α` and a new state of type `σ`.
-/

structure State (σ α : Type) where
  run : σ → (α × σ)


/-
  The `pure` operation creates a State computation that simply returns the given value
  and the unmodified state `s`. The `bind` operation sequences two State computations,
  passing the updated state `s'` from the first computation to the second.
-/

instance : Monad (State σ) where
  pure x := ⟨fun s => (x, s)⟩
  bind m f := ⟨fun s =>
    let (v, s') := m.run s
    (f v).run s'
  ⟩

/-
  We define three helper functions for working with the State monad:
  - `get` retrieves the current state.
  - `put` updates the state to a new value.
  - `modify` applies a function to the current state to produce a new state.
-/

def get : State σ σ :=
  ⟨fun s => (s, s)⟩
def set (s : σ) : State σ Unit :=
  ⟨fun _ => ((), s)⟩
def modify (f : σ → σ) : State σ Unit := do
  let s ← get
  set (f s)


/- Using the State Monad -/

/-
  We can use the State monad to simulate a global variable. For example,
  we can define a counter that can be incremented and read.
-/

def tick : State Nat Unit := do
  modify (fun n => n + 1)

def reset : State Nat Unit :=
  set 0

/-
  Each tick increments the counter by one. The reset operation sets the counter back to zero.
  We can define a computation that performs several ticks and reads the counter value.
-/
def ticker : State Nat (Nat × Nat) := do
  tick
  tick
  let n1 ← get
  reset

  [0:5].forM (fun _ => tick)
  let n2 ← get
  reset

  return (n1, n2)

/-
  To run `ticker`, we provide an initial state (e.g., `0`), and it returns the final result
  along with the final state (which is `0` again after the final reset).
-/

#eval ticker.run 0


namespace Laps

/-
  We can use more complex state structures as well. For example, we can define a lap timer
  that tracks the current time, total time, number of laps, best lap time, and average lap time.
  Our state structure `S` holds this information.
-/

structure S where
  current : Nat
  total : Nat
  laps : Nat
  bestLap : Option Nat
  avgLap : Float
deriving Repr

/-
  Convenience instance that allows us to write `{}` or `∅` to create the initial state.
-/
instance : EmptyCollection S where
  emptyCollection := ⟨ 0, 0, 0, none, 0.0 ⟩

/-
  Each tick increments the current time and total time by one.
  The reset operation sets the current time back to zero.
  The `lap` operation records a lap, updating the best lap time and average lap time accordingly.
-/
def tick : State S Unit := do
  modify (fun s => { s with current := s.current + 1, total := s.total + 1 })

def reset : State S Unit :=
  set {}

def lap : State S Unit := do
  let s ← get
  let lapTime := s.current
  let laps := s.laps + 1
  let bestLap := match s.bestLap with
    | some best => some (Nat.min best lapTime)
    | none => some lapTime
  let avgLap := s.total.toFloat / laps.toFloat
  set ⟨ 0, s.total, laps, bestLap, avgLap ⟩

/-
  As an example, consider we run three laps. These laps take 10, 12, and 8 ticks respectively.
-/

def lapTicker := do
  [0:10].forM (fun _ => tick)
  lap

  [0:12].forM (fun _ => tick)
  lap

  [0:8].forM (fun _ => tick)
  lap

  return ()

#eval lapTicker.run {}
#eval (do lapTicker; reset).run {}

end Laps


end Monads
