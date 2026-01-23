import Plausible

/- ## Quicksort Specification and Property-Based Testing -/

/-
  Quicksort is a classic sorting algorithm that works by selecting a 'pivot' element
  from the list and partitioning the other elements into two sublists according to
  whether they are less than or greater than the pivot. The sublists are then sorted
  recursively, and the sorted sublists are concatenated with the pivot to produce
  the final sorted list.
-/

partial def List.quicksort [Ord α] (list : List α) : List α :=
  match list with
  | nil => nil  -- Base case: an empty list is already sorted
  | pivot :: tail =>
    let left := tail.filter (λ x => Ord.compare x pivot |>.isLT)      -- Elements less than pivot
    let right := tail.filter (λ x => Ord.compare x pivot |>.isGT)     -- Elements greater than pivot
    left.quicksort ++ (pivot :: right.quicksort)  -- Combine the sorted sublists with the pivot

#eval List.quicksort [3, 1, 4, 2, 5]
#eval List.quicksort [5, 4, 3, 2, 1]
#eval List.quicksort [1]

/-
  Now that we have implemented the `quicksort` function, we can specify its expected
  behavior using properties that a correctly sorted list should satisfy. First,
  quicksort must yield a sorted list, that is: for any indices `i` and `j` such that `i < j`,
  the element at index `i` should be less than or equal to the element at index `j`.
-/

abbrev List.isSorted [Ord α] [Inhabited α] (l : List α) (i j : Nat) : Prop :=
  i < j ∧ j < l.length → (Ord.compare l[i]? l[j]? |>.isLE)

/-
  Again we can use property-based testing to check if our implementation satisfies this
  part of the specification.
-/
example (xs : List Int) (i j : Nat) : xs.quicksort.isSorted i j := by
  plausible

/-
  Our specification is not complete yet. For example, `fun xs => []` satisfies the
  `isSorted` property, but it is not a correct implementation of sorting. Therefore,
  we need to add another property: the sorted list must be a permutation of the original list.
  This means that the sorted list must contain exactly the same elements as the original list,
  possibly in a different order. One way to express this is to state that for any element `x`,
  the number of occurrences of `x` in the sorted list must be equal to the number of occurrences
  of `x` in the original list.
-/

abbrev List.isPermutation [Ord α] (l1 l2 : List α) (x : α) : Prop :=
  l1.countP (fun y => Ord.compare x y |>.isEq) = l2.countP (fun y => Ord.compare x y |>.isEq)

/-
  Again using `plausible` to test if this property holds, we find a problem:
-/

-- uncomment the following lines to see the test results
-- example (xs : List Int) (x : Int) : xs.quicksort.isPermutation xs x := by
--   plausible

/-
  We obtain the following counter-example:

  ```
  Found a counter-example!
  xs := [0, 1, 0, 0, -1, 1, -13, 0, -33, 0, 7, -1, 0, -33, -39]
  x := 0
  issue: 1 = 6 does not hold
  ```

  The sorted list appears to contain `1` occurrence of `0`, while the original list contains
  `6` occurrences of `0`. Let us inspect the sorted list:
-/

#eval [0, 1, 0, 0, -1, 1, -13, 0, -33, 0, 7, -1, 0, -33, -39].quicksort

/-
  Indeed, the redundant occurrences of `0` are missing from the sorted list.
  Can you fix the implementation of `quicksort` so that it satisfies this property?
  Does it still satisfy the `isSorted` property after your fix?
-/


/-
  Let us look at another case study, again involving sorting. This time, we will implement
  the treesort algorithm, which uses a binary search tree (BST) to sort a list of elements.
  A binary search tree is a binary tree where each node has at most two children, and for each
  node, all elements in the left subtree are less than the node's element, and all elements
  in the right subtree are greater than the node's element. The treesort algorithm works by
  inserting all elements of the list into a binary search tree, and then performing an in-order
  traversal of the tree to obtain the sorted list.
-/

namespace Treesort

inductive BinaryTree (α : Type) where
| empty
| node (elem : α) (left : BinaryTree α) (right : BinaryTree α)

def BinaryTree.toString [ToString α] : BinaryTree α → String
  | empty => "∅"
  | node elem left right =>
    "[" ++ ToString.toString elem ++ ": " ++ left.toString ++ " | " ++ right.toString ++ "]"

instance [ToString α] : Repr (BinaryTree α) where
  reprPrec tree _ := tree.toString

/-
  In-order traversal of the binary tree to produce a sorted list.
  This uses tail-recursion and starts from the right to avoid the
  subsequent `List.reverse` on the result that would be necessary
  had we started from the left.
-/
def BinaryTree.toList : BinaryTree α → List α → List α
  | empty, acc => acc
  | node elem left right, acc =>
    left.toList (elem :: right.toList acc)

def BinaryTree.insert [Ord α] (x : α) : BinaryTree α → BinaryTree α
  | empty => node x empty empty
  | node elem left right =>
    match Ord.compare x elem with
    | .lt => node elem (insert x left) right
    | _ => node elem left (insert x right)

def BinaryTree.fromList [Ord α] (lst : List α) : BinaryTree α :=
  lst.foldl (fun tree x => tree.insert x) empty

def treesort [Ord α] (lst : List α) : List α :=
  BinaryTree.fromList lst |>.toList []

/-
  The specification of treesort is the same as for quicksort: the output list must be sorted and
  must be a permutation of the input list. Hence, we already know how to test treesort:
-/

example (xs : List Int) (i j : Nat) : treesort xs |>.isSorted i j := by
  plausible

example (xs : List Int) (x : Int) : treesort xs |>.isPermutation xs x := by
  plausible

/-
  One thing to note is that proving treesort correct is quite involved and not
  an alternative to the lightweight property-based testing.
-/



/- ## Property-Based Testing with Custom Data Types -/

open Plausible
open Plausible.Arbitrary

/-
  So far, we only used property-based testing with built-in data types like `Nat` and `List`.
  However, in practice, we often want to test properties involving custom data types.
  For example, let's say we want to test properties about our `BinaryTree` data type (rather
  than whether `treesort` sorted a `List` correctly). To do this, we need to define a random
  generator for `BinaryTree`. We will only consider one example here, but the same principles
  apply to other custom data types as well.

  For example, consider a function that computes the sum of all elements in a binary tree.
-/

def BinaryTree.sum : BinaryTree Int → Int
  | empty => 0
  | node elem left right => elem + (sum left) - (sum right)

/-
  Let us test the following property: inserting an element `a` into a binary tree `t`
  and then computing the sum is the same as computing the sum of `t` plus `a`:
-/

-- uncomment the following lines to see the test results
-- example (t : BinaryTree Int) (a : Int) : (t.insert a |>.sum) = t.sum + a := by
--   plausible

/-
  Plausible tells us "Failed to create a `testable` instance" to indicate that it does
  not know how to generate random `BinaryTree` values. To fix this, we need to define
  two instances for `BinaryTree`:  `Arbitrary` and `Shrinkable`.
-/

/- Enumerate randomly generated binary trees -/
instance [Arbitrary α] : Arbitrary (BinaryTree α) where
  /- We need to provide a Gen (BinaryTree α). `Gen.sized` uses
     the size parameter to control the size of generated values. -/
  arbitrary := Gen.sized go
  where
    /- Given a target size, we generate random binary trees. -/
    go : Nat → Gen (BinaryTree α)
    | 0 => return BinaryTree.empty /- Size = 0 => empty tree-/
    | n+1 =>
        /- Otherwise, generate instances based on weight -/
        Gen.frequency (default := return BinaryTree.empty)
          [ (1, return BinaryTree.empty)
          , (3, do
              let elem ← arbitrary     /- choose an arbitrary element -/
              let left ← go (n / 2)    /- generate left subtree of size n/2 -/
              let right ← go (n / 2)   /- generate right subtree of size n/2 -/
              return BinaryTree.node elem left right)
          ]

/- When a counter example is found, it is often overly complicated. The `shrink`
   function suggests ways to reduce the example. The framework then tests the
   shrunk examples, or reports the original one. -/
instance : Shrinkable (BinaryTree α) where
  shrink
  | .empty => []
  | .node _ left right => [left, right]


set_option trace.plausible.success true
-- uncomment the following lines to see the test results
-- example (t : BinaryTree Int) (a : Int) : (t.insert a |>.sum) = t.sum + a := by
--   plausible

end Treesort
