import Plausible

/- # Specification and Property-Based Testing -/


/-
  In the past lectures, we have defined various functions and used unit testing
  to check their correctness on specific inputs. However, unit tests can only cover
  a finite number of cases and may miss edge cases or bugs that only appear under
  certain conditions. Are there other lightweight approaches for gaining confidence
  in the correctness of our functional programs?

  One shortcoming of our previous programs is that we did not even specify what
  they were supposed to do. For example, consider again List.reverse:
-/

namespace Lists

def reverse (xs : List α) : List α :=
  match xs with
  | [] => []
  | x :: xs => [x] ++ reverse xs

/-
  Without a specification, we cannot even say what "correctness" means for this function.
  A specification describes the intended behavior of a function in a precise way. One way
  to specify List.reverse is to state properties that it should satisfy. For example:

  - for any list xs, length (reverse xs) = length xs
  - for any list xs, reverse (reverse xs) = xs
  - for any value x, reverse [x] = [x]
  - for any lists xs and ys, reverse (xs ++ ys) = reverse ys ++ reverse xs

  Now that we have a specification of how reverse should behave, how can we check whether our
  implementation satisfies it? Of course, we could try to prove these properties using pen and paper.
  However, this can be time-consuming, especially for more complex functions. Clearly, proofs by
  pen and paper are not scalable for practical software development.

  Maybe we can use more mechanic (i.e., tool-supported) techniques for checking these properties?
  The first step is to express our properties as code (rather than as comments). Lean includes
  a language for writing logical formulas called "propositions", which are programs of type `Prop`:
-/

abbrev reverse_same_length (xs : List α) : Prop :=
  (reverse xs).length = xs.length

abbrev reverse_involution (xs : List α) : Prop :=
  reverse (reverse xs) = xs

abbrev reverse_singleton_id (x : α) : Prop :=
  reverse [x] = [x]

abbrev reverse_append (xs ys : List α) : Prop :=
  reverse (xs ++ ys) = reverse ys ++ reverse xs

/-
  Note that the above four statements define propositions, which are _not_ executable programs.
  In particular, we use the equality operator `=` for propositions, which is different from
  the computational equality operator `==` used in programs.

  Now that we have these propositions, what can we do with them?
  The first thing we can do is unit testing, similar to what we have done before:
-/
#eval reverse_same_length [1,2,3]
#eval reverse_same_length [4,5,6]

#eval reverse_involution ([] : List Int)
#eval reverse_involution [1,2,3]

#eval reverse_singleton_id 42
#eval reverse_singleton_id "hello"

#eval reverse_append [1,2,3] []
#eval reverse_append [] [1,2,3]

/-
  All the tests succeed, but we have only checked a few specific cases. Can we do better?
-/


/- ## Property-Based Testing -/

/-
  A more powerful technique is property-based testing. Instead of checking the properties
  on a few specific inputs, we can use a tool to generate many random inputs and check
  whether the properties hold for all of them. This approach can uncover edge cases
  and bugs that we might not have thought of.

  Property-based testing frameworks exist for various programming languages. In Lean,
  the `plausible` tactic from the Plausible library allows us to perform property-based
  testing. We can use it to check our properties as follows:
-/

example (xs : List α) : reverse_same_length xs :=
  by plausible

example (xs : List α) : reverse_involution xs :=
  by plausible

example : reverse_singleton_id α :=
  by plausible

/-
  We define the tests as `example` statements, whose result is discarded. The type of the
  example is the property we want to check. We then invoke the `plausible` tactic through
  `by plausible`, which automatically generates random test inputs and checks whether
  the property holds for all of them. If a counter-example is found, `plausible` reports it.
  In the two examples above, `plausible` did not find any counter-examples, indicating that
  our implementation of `reverse` satisfies these properties for the tested inputs.

  We can similarly check the remaining property:
-/

-- uncomment the following lines to see the test results
-- example (xs ys : List α) : reverse_append xs ys := by
--   plausible

/-
  Oops, what happened? `plausible` found a counter-example that violates the property!

  ```
  Found a counter-example!
  α := "ULift Int"
  xs := [0]
  ys := [1]
  issue: [ULift.up 0, ULift.up 1] = [ULift.up 1, ULift.up 0] does not hold
  ```

  The counter-example shows that for the lists `[0]` and `[1]`, the property
  `reverse (xs ++ ys) = reverse ys ++ reverse xs` does not hold. The `issue` line
  tries to explain the failure, but it may be a bit confusing due to the use of `ULift`.
  Essentially, the counter-example is that `reverse ([0] ++ [1])` yields `[0, 1]` rather
  than `[1, 0]`.

  Can you fix the implementation of `reverse` so that it satisfies all four properties?
-/


/- ## Testing Tail-Recursive Reverse -/

/-
  Recall that our original implementation of `reverse` was not very efficient, as it
  had time complexity O(n²) due to the use of list appending. A more efficient implementation
  uses an accumulator and is tail-recursive:
-/

def reverseTRAux (ys acc : List α) : List α :=
  match ys with
  | [] => acc
  | y :: ys' => reverseTRAux ys' (y :: acc)

def reverseTR (xs : List α) : List α :=
  reverseTRAux xs []

/-
  How can we specify the intended behavior of `reverseTR`? We can use the same properties
  we defined earlier for `reverse`, and redefine them for `reverseTR`. For example:
-/

example (xs : List α) : (reverseTR xs).length = xs.length :=
  by plausible

/-
  However, we can use another approach. Since we already have a correct definition of `reverse`,
  we can specify that `reverseTR` should behave the same as `reverse`. That is, we use
  `reverse` as a reference implementation for `reverseTR`. Then we only need to check that
  `reverseTR xs = reverse xs` for all lists `xs`.
-/

/- Uncomment the following line to see which tests were generated. -/
-- set_option trace.plausible.success true

-- uncomment the following lines to see the test results
-- example (xs : List α) : reverseTR xs = reverse xs := by
--   plausible

/-
  We can optionally pass a configuration to `plausible` to control the number of tests
  and the maximum size of generated inputs. For example, to run 1000 tests with
  inputs of size up to 1000, we can invoke `plausible` as follows:
-/
  -- plausible (config := {numInst := 1000, maxSize := 1000})


/- ## Proving Properties about Reverse -/

namespace Theorems

/-
  While property-based testing is a powerful technique for gaining confidence
  in the correctness of our programs, it does not provide absolute guarantees.
  If we want to be certain that our implementation satisfies the specified properties,
  we need to prove them formally. Since Lean is not only a functional programming language
  but also an interactive theorem prover, we can use it to write formal proofs of our
  properties.

  NB: This part of the material is optional and not required for the course. Students
  will not have to read or write proofs in Lean for the assignments or exams.
-/

-- theorem reverse_same_length : (reverse xs).length = xs.length := by
--   induction xs with
--   | nil => simp [reverse]
--   | cons x xs ih => simp [reverse]; apply ih

-- theorem reverse_involution_aux : reverse (xs ++ [x]) = x :: reverse xs := by
--   induction xs with
--   | nil => simp [reverse]
--   | cons y ys ih => simp [reverse]; rw [ih]; trivial

-- theorem reverse_involution : reverse (reverse xs) = xs := by
--   induction xs with
--   | nil => simp [reverse]
--   | cons x xs ih => simp [reverse]; rw [reverse_involution_aux, ih]

-- theorem reverse_singleton_id : reverse [x] = [x] := by
--   simp [reverse]

-- theorem reverse_append : reverse (xs ++ ys) = reverse ys ++ reverse xs := by
--   induction xs with
--   | nil => simp [reverse]
--   | cons x xs ih => simp [reverse]; rw [ih]; simp

end Theorems
end Lists
