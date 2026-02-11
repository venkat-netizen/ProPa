
/- # Composing Monads for Greater Effect -/

namespace Composition

/-
  We have seen how to define and use monads to encapsulate effects such as state,
  errors, or IO. However, real-world applications often require multiple effects to be
  handled simultaneously. In this section, we explore how to compose monads to create
  more complex effectful computations.
-/

/- ## Motivating Example -/

namespace FailingExample

/-
  The Except monad allows us to handle computations that may fail with an error message.
-/

def parseInt (s : String) : Except String Int :=
  match s.toInt? with
  | some n => return n
  | none => throw s!"Invalid integer: {s}"

/-
  The State monad (called `StateM` in Lean's standard library) allows us to
  accumulate a sum of integers:
-/

def runningSum (i : Int) : StateM Int Unit := do
  modify (· + i)

/-
  What happens if we want to parse a list of strings into integers that we sum up?
  We need both error handling (for invalid integers) and state (to keep track of the sum).
-/

-- def runningSumString (input : String) : StateM Int Unit := do
--   let i ← parseInt input
--   runningSum i

-- def runningSumString' (input : String) : Except String Unit := do
--   let i ← parseInt input
--   runningSum i

-- def runningSumStrings (inputs : List String) : StateM Int Unit := do
--   for input in inputs do
--     runningSumString input

end FailingExample

/-
  The above code does not compile because `parseInt` is a `Except String` computation, while
  `runningSum` is a `StateM Int` computation. When we want to combine monadic computations,
  we need them to be in the same monad. That is, we need a single `ExceptStateM` monad that
  supports both `throw` and `modify`:
-/

namespace ComposedMonadExample

/-
  We can define a new monad that combines the effects of `Except` and `State`.
  We have to be very careful to correctly model both the state and the possibility
  of failure. We then can instantiate type class `Monad` to get the usual monadic
  operations and `do` notation.
-/
structure ExceptStateM (σ : Type) (ε : Type) (α : Type) where
  run : σ → Except ε (α × σ)

instance {σ ε} : Monad (ExceptStateM σ ε) where
  pure a := ⟨ fun s => Except.ok (a, s) ⟩
  bind f g := ⟨ fun s =>
    match f.run s with
    | Except.error e => Except.error e
    | Except.ok (a, s') => (g a).run s' ⟩

/-
  Now we can define the operations for throwing errors and modifying state within this combined monad.
  The pre-defined operations `throw` and `modify` don't work for our new monad, because they expect
  `Except` and `StateM` respectively, so we need to define new versions that work with `ExceptStateM`.
-/
def throw {σ ε α} (e : ε) : ExceptStateM σ ε α :=
  ⟨ fun _ => Except.error e ⟩

def modify {σ ε} (f : σ → σ) : ExceptStateM σ ε Unit :=
  ⟨ fun s => Except.ok ((), f s) ⟩

/-
  Finally, we can rewrite our `processString` and `processStrings` functions to use the new `ExceptStateM` monad.
-/
def parseInt (s : String) : ExceptStateM σ String Int :=
  match s.toInt? with
  | some n => return n
  | none => throw s!"Invalid integer: {s}"

def runningSum (i : Int) : ExceptStateM Int ε Unit := do
  modify (· + i)

/-
  Since `parseInt` and `runningSum` are now in the same monad, we can easily compose them to process a list of strings
  and accumulate their sum in the state, while escalating any errors that may occur.
-/
def processString (input : String) : ExceptStateM Int String Unit := do
  let i ← parseInt input
  runningSum i

def processStrings (inputs : List String) : ExceptStateM Int String Unit := do
  for input in inputs do
    processString input

#eval processStrings ["1", "2", "3", "4"] |>.run 0 -- This will succeed and produce the sum 10
#eval processStrings ["1", "2", "three", "4"] |>.run 0 -- This will fail with an error message about "three"

/-
  This example illustrates how we can compose monads to create a new monad that supports multiple effects.
  By defining the combined monad and its operations, we can write code that seamlessly integrates both error
  handling and state management without having to worry about the underlying mechanics of how these effects
  are implemented.

  Unfortunately, we had to write a lot of boilerplate code to define the combined monad and its operations:
  - We had to define the `ExceptStateM` structure to represent computations that have both state and error effects.
  - We had to implement the `Monad` instance for `ExceptStateM` to get the `pure` and `bind` operations.
  - We had to define new versions of `throw` and `modify` that work with our new monad.

  In practice, we would like to have a more systematic way to compose monads without having to write all this boilerplate code.
  This is where the concept of monad transformers comes in, which we will explore in the next section.
-/

end ComposedMonadExample


/- ## Monad Transformers -/

/-
  To combine monads in a more systematic way, we can use the concept of monad transformers. Intuitively,
  a monad transformer is a wrapper around an existing monad that adds new effects to it. For example, we
  can take an `Except ε` monad and transform it using the `StateT σ` monad transformer to get a new monad
  that supports both state and error handling. Let us see how this works in practice.
-/

namespace MonadTransformers

/-
  Like a monad, a monad transformer is type constructor. However, it takes the wrapped monad `m` as an additional
  parameter. For example, recall the `StateM σ` monad:

      structure StateM (σ : Type) (α : Type) where
        run : σ → (α × σ)

  We can generalize this into a monad transformer `StateT σ m`:
-/

structure MyStateT (σ : Type) (m : Type → Type) (α : Type) where
  run : σ → m (α × σ)

structure MyExceptT (ε : Type) (m : Type → Type) (α : Type) where
  run : m (Except ε α)

/-
  The essence is that the resulting computation happens in the monad `m`, which can be any monad that we choose to wrap.
  For example, if we take `m` to be `Except ε`, then `StateT σ (Except ε) α` represents computations that have both state
  and error effects. If we choose `m` to be `IO`, then `StateT σ IO α` represents computations that have both state and
  IO effects. The beauty of monad transformers is that we can create an arbitrarily deep stack of them to combine
  multiple effects without having to write new monads for every combination.

  For each monad transformer, we have to define an instance of monad:
-/

instance {σ m} [Monad m] : Monad (MyStateT σ m) where
  pure a := ⟨ fun s => pure (a, s) ⟩ -- this uses the pure of `m`
  bind f g := ⟨ fun s => do -- this do block uses the bind of `m`
    let (a, s') ← f.run s
    (g a).run s' ⟩

instance {ε m} [Monad m] : Monad (MyExceptT ε m) where
  pure a := ⟨ pure (Except.ok a) ⟩ -- this uses the pure of `m`
  bind f g := ⟨ do -- this do block uses the bind of `m`
    let ea ← f.run
    match ea with
    | Except.error e => pure (Except.error e)
    | Except.ok a => (g a).run ⟩

/-
  These monad instances are slightly more complex than the ones for simple monads, but they follow a systematic pattern.
  The `pure` operation simply lifts a pure value into the combined monad (using `pure` of the underlying  `m`). The `bind`
  operation sequences computations while correctly handling the effects of both monads (using `bind` of `m`).

  Our auxiliary functions only depend on their respective monad transformers.
-/

def MyStateT.modify [Monad m] (f : σ → σ) : MyStateT σ m Unit :=
  ⟨ fun s => pure ((), f s) ⟩

def MyExceptT.throw [Monad m] (e : ε) : MyExceptT ε m α :=
  ⟨ pure (Except.error e) ⟩

/-
  With these monad transformer instances and auxiliary functions, we can now compose effects. For example, if we want to
  combine `Except String` and `State Int`, we can use the monad `StateT Int (Except String)` that supports both error handling
  and state management.

  (In the examples, we use the built-in `StateT` and `ExceptT` monad transformers from Lean's standard library,
   which are defined similarly to the ones we have shown here, but with some additional helper functions and instances for convenience.)
-/

namespace Monad1

abbrev M := StateT Int (Except String)

def parseInt (s : String) : M Int :=
  match s.toInt? with
  | some n => pure n
  | none => throw s!"Invalid integer: {s}"

def runningSum (i : Int) : M Unit := do
  modify (· + i)

def processString (input : String) : M Unit := do
  let i ← parseInt input
  runningSum i

def processStrings (inputs : List String) : M Unit := do
  for input in inputs do
    processString input

#eval processStrings ["1", "2", "three", "4"] |>.run 0

end Monad1

/-
  This is the same program as for `ExceptStateM`, but we were able to reuse monads and monad transformers from the standard library,
  without having to write any boilerplate code to define the combined monad or its operations. We can easily swap out the underlying
  or add more effects by using additional monad transformers. For example, we can add the `IO` monad:
-/

namespace Monad2

abbrev M := StateT Int (ExceptT String IO)

/-
  We can use `IO` to catch and log errors when a parse error occurs inside `processString`, rather
  than aborting the entire computation:
-/

def parseInt (s : String) : M Int :=
  match s.toInt? with
  | some n => pure n
  | none => throw s!"Invalid integer: {s}"

def runningSum (i : Int) : M Unit := do
  modify (· + i)

def processString (input : String) : M Unit := do
  let i ← parseInt input
  runningSum i

def processStrings (inputs : List String) : M Unit := do
  for input in inputs do
    tryCatch -- this has changed compared to `processStrings` above
      (processString input)
      (fun msg => IO.println s!"Skipping erroneous input '{input}': {msg}")

#eval processStrings ["1", "2", "three", "4"] |>.run 0 |>.run

end Monad2

/-
  One important consideration we have glossed over is that the order of monad transformers matters. When we compose monads
  using monad transformers, we have to choose an order in which to stack them. This is because the way effects are
  handled depends on the structure of the combined monad, and different orders can lead to different semantics.
  For example, `StateT σ (Except ε)` and `ExceptT ε (State σ)` are not the same monad, and they have different semantics
  for how state and errors interact:

  - In `StateT σ (Except ε)`, if an error occurs, the state is discarded and the error is returned immediately.
  - In `ExceptT ε (State σ)`, if an error occurs, the state is still updated before the error is returned.

  This means that the choice of how to stack monad transformers can affect the behavior of our program, and we
  need to be mindful of this when designing our monadic computations.

  Another important detail is that we need to lift operations from the underlying monads into the combined monad. For example,
  if we want to use `throw` from `Except` in our combined monad `StateT σ (Except ε)`, we need to define a way to lift it into
  the combined monad. Similarly, to use `IO.println` in `StateT σ (ExceptT ε IO)`, we need to lift it twice: once into `ExceptT ε IO`
  and then into `StateT σ (ExceptT ε IO)`. This is a common pattern when working with monad transformers, and it requires us to
  define helper functions that allow us to lift operations from one monad into another. Lean supports this pattern through the
  `MonadLift` type class:
-/

#check MonadLift

class MyMonadLift (m : Type → Type) (n : Type → Type) where
  /-- Translates an action from monad `m` into monad `n`. -/
  monadLift : {α : Type} → m α → n α
  -- liftM is used as a synonym for monadLift

instance [Monad m] : MonadLift m (MyStateT σ m) where
  monadLift {α} (ma : m α) : MyStateT σ m α :=
    ⟨ fun s => do
        let a ← ma
        pure (a, s) ⟩

instance [Monad m] : MonadLift m (MyExceptT ε m) where
  monadLift {α} (ma : m α) : MyExceptT ε m α :=
    ⟨ do
        let a ← ma
        pure (Except.ok a) ⟩

/-
  Now we can use our own monad transformers and their lifting to implement the example.

  (Lifting trycatch is more complicated, and we do not cover it here.)
-/

namespace Monad3

abbrev M := MyStateT Int (MyExceptT String IO)

def parseInt (s : String) : M Int :=
  match s.toInt? with
  | some n => pure n
  | none => liftM (m := MyExceptT String IO) (n := M) $ MyExceptT.throw s!"Invalid integer: {s}"

def runningSum (i : Int) : M Unit := do
  MyStateT.modify (· + i)

/-
  We need to lift `MyExceptT.throw` into `M` to use it in `parseInt`. We can do this using the `MonadLift`
  instance we defined above. For `MyStateT.modify`, we can call it directly since `StateT` is the outermost
  monad on our stack.
-/

end Monad3

end MonadTransformers


/-
  There are more advanced patterns for working with monad transformers, such as using type classes to abstract
  over the specific monad stack, or using libraries like `mtl` in Haskell that provide a more convenient interface
  for working with monad transformers. However, the basic idea of composing monads using monad transformers is a
  powerful technique that allows us to build complex effectful computations in a modular and reusable way.

  In the rest of this class, we explore how we can use monads and monad transformers to implement a command-line shell.
  The code is in the subfolder `Functional/Effectful/Shell`, where design our own monadic interface for shell operations.
  See:
  - Monad.lean
  - Commands.lean
  - Paths.lean
  - Execute.lean
  - MonadImpl.lean
  - Main.lean
-/



end Composition
