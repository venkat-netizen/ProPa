import Plausible
import Functional.Specification.Sorting

open Plausible

/-
  One issue we observed during class was that we may generate many random inputs
  that fail the preconditions of our property. For example, consider again the
  property that a list is sorted:

  abbrev List.isSorted [Ord α] [Inhabited α] (l : List α) (i j : Nat) : Prop :=
    i < j ∧ j < l.length → (Ord.compare l[i]? l[j]? |>.isLE)

  For this property, we may generate and test many indices `i` and `j` where either
  `i < j` or `j < l.length` fail. In this case, the implication automatically holds
  and we have not actually tested our function. If we want to avoid this situation
  and ensure we only consider valid indices, we need to tailor our random input
  generator.
-/

/-
  A wrapper type that indicates we want numbers between `lower` and `upper`
-/
structure Bounded (lower upper : Nat) where
  num : Nat
deriving Repr

/-
  Random input generator for `Bounded` that chooses a number between `lower` and `upper`.
-/
instance : Arbitrary (Bounded lower upper) where
  arbitrary := do
    let size ← Gen.getSize -- the target size
    if h: size == 0 || (upper - lower) <= 0
    then Except.error (GenError.genError "impossible to generate value")
    else Bounded.mk <$> Gen.chooseNatLt lower upper (by grind)

instance : Shrinkable (Bounded lower upper) where

#sample Bounded 0 0
#sample Bounded 0 1
#sample Bounded 0 2
#sample Bounded 0 4
#sample Bounded 0 8
#sample Bounded 1 2
#sample Bounded 2 2
#sample Bounded 2 4
#sample Bounded 2 8
#sample Bounded 4 1
#sample Bounded 4 2
#sample Bounded 4 4
#sample Bounded 4 8

set_option trace.plausible.success true

/-
  Require random inputs:
  - a list `l : List Int`
  - an index `i` between `0` (inclusive) and `l.length - 1` (exclusive)
  - an index `j` between `i + 1` (inclusive) and `l.length` (exclusive)
-/
example (l : List Int) (i : Bounded 0 (l.length - 1)) (j : Bounded (i.num + 1) l.length) :
  l.quicksort.isSorted i.num j.num := by
  plausible
