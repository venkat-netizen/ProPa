import Functional.Effectful.Monads
import Testing.Assert

namespace Monads
/-
#### Exercise 1
Use the `Except` monad to implement a function `divideM` which divides a natural number `m` by `n`.
Throw the error message `"Division by zero!"` when `n` is zero.
-/
def Nat.divideM (m n : Nat) : Except String Nat :=
  -- SOLUTION
  match n with
  | 0 => throw "Division by zero!"
  | _ => return (m / n)
  -- END

#assert (Nat.divideM 3 1) == Except.ok 3
#assert (Nat.divideM 3 2) == Except.ok 1
#assert (Nat.divideM 3 3) == Except.ok 1
#assert (Nat.divideM 3 0) == Except.error "Division by zero!"
#assert (Nat.divideM 3 4) == Except.ok 0
#assert (Nat.divideM 0 0) == Except.error "Division by zero!"

/-
#### Exercise 2
Use the `Except` monad to implement a monadic zip function on lists.
Throw the error message `"Length mismatch!"` if the two input lists don't have the same length.
-/
def List.zipM  (xs : List α) (ys : List β) : Except String (List (α × β)) :=
  -- SOLUTION
  if xs.length != ys.length then
    throw "Length mismatch!"
  else
    return xs.zip ys
  -- END

#assert (List.zipM [1, 2, 3] [4, 5, 6]) == Except.ok [(1, 4), (2, 5), (3, 6)]
#assert (List.zipM [1, 2] [4, 5, 6]) == Except.error "Length mismatch!"
#assert (List.zipM [1, 2, 3] [4, 5]) == Except.error "Length mismatch!"
#assert (List.zipM ([] : List Nat) ([] : List Nat)) == Except.ok []
#assert (List.zipM ([] : List Nat) [4, 5, 6]) == Except.error "Length mismatch!"

/-
#### Exercise 3
Supopse we are building a database for a wizard's library.
Every magic spell is derived from older, more fundamental spells.

A spell is usually composed of two parts:
- A **base** spell (the core effect).
- A **modifier** spell (which alters the effect, like making it faster or stronger).

However, the "Ancient Runes" (the very first spells) have no parents.
They are raw magic.
Some simple spells might have a **base** but no **modifier**.

We represent the lack of a parent spell (for Ancient Runes) using `Option`.
-/
structure Spell where
  name : String
  base : Option Spell
  modifier : Option Spell
deriving Repr, BEq

/-
Here are the two ancient runes.
-/

def fire : Spell := {
  name := "Fire",
  base := none,
  modifier := none
}

def wind : Spell := {
  name := "Wind",
  base := none,
  modifier := none
}


/- Here are two derived spells. -/

/-
`fireball` is created by using `fire` as a base and `wind` to propel it.
-/
def fireball : Spell := {
  name := "Fireball",
  base := some fire,
  modifier := some wind
}

/- `explosion` is a `fireball` modified by more `fire`.
-/
def explosion : Spell := {
  name := "Explosion",
  base := some fireball,
  modifier := some fire
}

/-
#### Exercise 4
Use the `do` notation to find the base of the base of a spell.
-/
def baseOfBaseWithDo (s : Spell) : Option Spell := do
  -- SOLUTION
  let base₁ ← s.base
  base₁.base
  -- END

-- Now, do the same with the bind operator `>>=`.
def baseOfBaseWithBind (s : Spell) : Option Spell :=
  -- SOLUTION
  s.base >>= Spell.base
  -- END

#assert (baseOfBaseWithDo explosion) == some fire
#assert (baseOfBaseWithDo fireball) == none
#assert (baseOfBaseWithDo fire) == none
#assert (baseOfBaseWithDo wind) == none
#assert (baseOfBaseWithBind explosion) == some fire
#assert (baseOfBaseWithBind fireball) == none
#assert (baseOfBaseWithBind fire) == none
#assert (baseOfBaseWithBind wind) == none

/-
#### Exercise 5
You have found a torn page in an ancient tome containing lists of potential "forms" and "elements".
You don't know which combination creates the correct spell, so you must generate every possible
combination to test them all.


Assume you have two lists:
- `forms : [String]` (e.g. ["Ball", "Ray", "Cone"])
- `elements : [String]` (e.g. ["Fire", "Ice", "Slime"])

Return a list combining every form with every element with a space in between.
Example: `"Fire Ball"`, `"Ice Ball"`, `"Slime Ball"`, `"Fire Ray"`, …

Use the `do` notation.
-/
def generateGrimoire (forms elements : List String) : List String := do
  -- SOLUTION
  let f ← forms
  let e ← elements
  return s!"{f} {e}"
  -- END

-- SOLUTION:
-- The solution above after applying the monad
def generateGrimoireDesugared (forms elements : List String) : List String :=
  forms.flatMap (fun f =>
    elements.flatMap (fun e =>
      [s!"{f} {e}"]
    )
  )
-- END

#assert (generateGrimoire ["Ball", "Ray", "Cone"] ["Fire", "Ice", "Slime"])
  == ["Ball Fire", "Ball Ice", "Ball Slime", "Ray Fire", "Ray Ice", "Ray Slime", "Cone Fire", "Cone Ice", "Cone Slime"]

/-
#### Exercise 6
A spell's power isn't static; it changes based on where you are standing (the "Environment").
A "Fireball" is devastating in a Volcano but weak in the Ocean.
Instead of passing the Environment variable to every single helper function manually, we use the
`Reader` monad to access it implicitly.
-/

inductive Env where
  | Volcano
  | Ocean
deriving BEq, Repr


/-
Return a damage as `Nat` based on the spell name and the environment.
1. Get the environment using `read`
2. If the spell is `"Fireball"` and the env is `"Volcano"`, return `100`
3. If the spell is `"Fireball"` and the env is `"Ocean"`, return `10`
4. Otherwise, return `50`
-/
open Env
def spellPower (spellName : String) : Reader Env Nat := do
  -- SOLUTION
  let env ← read
  match spellName, env with
  | "Fireball", Volcano => return 100
  | "Fireball", Ocean => return 10
  | _, _ => return 50
  -- END

#assert (spellPower "Fireball" |>.run Volcano) == 100
#assert (spellPower "Fireball" |>.run Ocean) == 10
#assert (spellPower "Explosion" |>.run Ocean) == 50
#assert (spellPower "Explosion" |>.run Volcano) == 50

/-
#### Exercise 7
Casting spells requires "mana". If a wizard runs out of mana, his spells will fail.
We want to write a program that simulates a sequence of spells and tracks the wizard's mana pool
automatically.
-/

abbrev Mana := Nat

-- The mana cost for each spell
def spellCost (s : String) : Mana :=
  match s with
  | "Fireball" => 10
  | "Shield"   => 5
  | "Spark"    => 1
  | _          => 0 -- it's just a verbal taunt

/-
1. Check the current mana level
2. Determine the cost of the requested spell
3. If you have enough mana:
  1. Reduce your mana by the cost
  2. Return `true` (successful casting)
4. Otherwise (not enough mana):
  1. Don't change your mana
  2. Return `false`
-/
def cast (spellName : String) : State Mana Bool := do
  -- SOLUTION
  let mana ← get
  let cost := spellCost spellName
  if mana >= cost then
    set (mana - cost)
    return true
  else
    return false
  -- END

def battle : State Mana (List Bool) := do
  let r1 <- cast "Fireball" -- Costs 10
  let r2 <- cast "Fireball" -- Costs 10
  let r3 <- cast "Shield"   -- Costs 5
  let r4 <- cast "Spark"    -- Costs 1
  let r5 <- cast "Fireball" -- Costs 10
  return [r1, r2, r3, r4, r5]

#assert (battle.run 0) == ([false, false, false, false, false], 0)
#assert (battle.run 100) == ([true, true, true, true, true], 64)
#assert (battle.run 50) == ([true, true, true, true, true], 14)
#assert (battle.run 1) == ([false, false, false, true, false], 0)
#assert (battle.run 7) == ([false, false, true, true, false], 1)

/-
#### Exercise 8
A wizard cannot just think about a spell, they must speak it aloud.
However, magic is dangerous. If you mispronounce the words, the spell might fail or backfire.
We will write the interface that listens to the wizard's voice and shows the result.

1. Print the message: `"You raise your wand. Which spell do you choose?"`
2. Read the user's input as a spell name.
3. Check the input:
  - In the case of `"Fireball"`, print: `"BOOM! You roast the target."`
  - In the case of `"Shield"`, print: `"A shimmering barrier appears."`
  - Otherwise, print: `"You stuttered. The magic fizzles out."`
-/

def castSpell : IO Unit := do
  -- SOLUTION
  IO.println "You raise your wand. Which spell do you choose?"
  let stdin ← IO.getStdin
  let input ← stdin.getLine
  match input with
  | "Fireball" => IO.println "BOOM! You roast the target."
  | "Shield" => IO.println "A shimmering barrier appears."
  | _ => IO.println "You stuttered. The magic fizzles out."
  -- END

/-
#### Exercise 9
You are climbing the "Tower of Eternity."
Each floor of the tower has a specific environment (`Env`).
You are the wizard, and you have health and mana as state.

You need a program where functions can:
- Read the room's environment (without passing it around manually)
- Modify your HP/mana (without returning new state tuples manually)

Here is the definition of a player state:
-/
structure PlayerState where
  hp : Nat
  mana : Mana
deriving Repr, BEq

instance : ToString PlayerState where
  toString state := s!"HP: {state.hp}, Mana: {state.mana}"

/-
`Game` is a wrapper of a function which reads the current environment and player state and returns
a tuple of the result and the new player state.
-/
structure Game (α : Type) where
  runGame : Env → PlayerState → α × PlayerState

/-
#### Exercise 9.1
Implement the `Monad` instance for `Game`.
-/
instance : Monad Game where
  -- SOLUTION
  pure x := ⟨fun _ st => (x, st)⟩
  bind game f :=
    ⟨
      fun env st =>
        let (a, st') := game.runGame env st
        let b := f a
        b.runGame env st'
    ⟩
  -- END

/-
#### Exercise 9.2
Implement the following helper functions.
-/

-- Return the current environment
def getEnv : Game Env :=
  -- SOLUTION
  ⟨fun env st => (env, st)⟩
  -- END

-- Return the current state
def getState : Game PlayerState :=
  -- SOLUTION
  ⟨fun _ st => (st, st)⟩
  -- END

-- Set the state to `st`
def setState (st : PlayerState) : Game Unit :=
  -- SOLUTION
  ⟨fun _ _ => ((), st)⟩
  -- END

/-
#### Exercise 9.3
1. Get the environment and state
2. Calculate the cost:
  - If the spell name is `"Fireball"` and the environment is `"Volcano"` the cost is 0 mana
  - Otherwise, 10 mana
3. Apply effects:
  - If you have enough mana: Deduct cost and return `"Spell cast!"`
  - If not enough mana: Deduct 5 HP (Blood Magic fallback!) and return `"Cast with blood magic!"`
  - If HP drops to 0 or less: Return `"You died."`
-/
def bossFight (spellName : String) : Game String := do
  -- SOLUTION
  let env ← getEnv
  let st ← getState
  let cost := if spellName == "Fireball" && env == Volcano then 0 else 10
  if st.mana >= cost then
    setState { st with mana := st.mana - cost }
    return "Spell cast!"
  else
    let newHP := st.hp - 5
    setState { st with hp := newHP }
    if newHP == 0 then
      return "You died."
    else
      return "Cast with blood magic!"
  -- END

-- 5. Execution Example
-- We simulate a fight in a volcano
def startState := { hp := 5, mana := 5 : PlayerState }

def sim : Game (List String) := do
  let r1 ← bossFight "Fireball"
  let r2 ← bossFight "Fireball"
  let r3 ← bossFight "Shield"
  return [r1, r2, r3]

#assert (sim.runGame Volcano startState)
  == (["Spell cast!", "Spell cast!", "You died."], { hp := 0, mana := 5 })

end Monads

/-
If you finish all exercises, you can play the game you just built directly from the command line.
You can test different scenarios by changing the environment, the initial state, and the spell list.

Try running this command in your terminal:
```bash
lake -q exe game Volcano 50 10 Fireball Ice Fireball Ice Ice
```
This starts the game in the volcano environment with 50 HP and 10 mana.
It then attempts to cast the sequence of spells provided (Fireball, Ice, etc.).
The program will print the battle log and the final result.
-/
open Monads

def main (args : List String) : IO Unit := do
  match args with
  | (envStr :: hpStr :: manaStr :: spells) =>
    match (hpStr.toNat?, manaStr.toNat?) with
    | (some hp, some mana) =>
      match parseEnv envStr with
      | some validEnv =>
        let startState := { hp := hp, mana := mana : PlayerState }
        let simulation := spells.mapM bossFight

        let (logs, finalState) := simulation.runGame validEnv startState

        IO.println s!"### Simulation in {repr validEnv} ###"
        for log in logs do
          IO.println log
        IO.println "----------------------"
        IO.println s!"Final State: {repr finalState}"
      | none => IO.println s!"Error: Unknown environment '{envStr}'! Allowed: Volcano, Ocean"
    | _ => IO.println "Error: HP and mana must be natural numbers!"
  | _ => IO.println "Usage: <environment> <HP> <mana> <Spell1> <Spell2> …"
  where
    parseEnv s :=
      match s with
      | "Volcano" => some .Volcano
      | "Ocean"   => some .Ocean
      | _         => none
