/- # Recursive Data Types and Recursive Functions -/

import Testing

/- Used here to hide the globally defined `List` data type. -/
namespace MyList


/- ## Recursive Data Types -/

/-
  We have previously seen inductive data types, but they were not recursive.
  A recursive data type is one that refers to itself in its definition.
  This allows us to define complex, repetitive structures like lists and trees.
  Let us study how to define and work with recursive data types, starting with lists.
-/

/-
  To understand how lists work, we'll build our own.
  A list is either empty (Nil) or it has a head element and a tail list (Cons).
  The `List` data type is recursive because the `tail` in `Cons` is itself a `List`.
  This means, we can construct arbitrarily long lists by chaining `Cons` constructors.
-/
inductive List (α : Type) where
  | nil
  | cons (hd : α) (tail : List α)
  deriving Repr, BEq

/-
  New concept: type parameters

  Notice that our `List` type has a type parameter `α`. This means that `List` is a
  generic data type that can hold elements of any type. For example, `List Nat` is a
  list of natural numbers, whereas `List String` is a list of strings. This allows us to
  create lists that are flexible and reusable for different types of data. However,
  all list elements must be of the same type, that is, the list is homogeneous. Technically,
  a list `List Nat` behaves as if we substituted `Nat` for `α` everywhere in the definition,
  so that `Cons` has type `Nat → List Nat → List Nat`.

  Here are some examples of lists using our custom `List` type.
-/

-- Open the data type so we can write `Nil` and `Cons` instead of `List.Nil` and `List.Cons`
open List

#check cons 1 nil  -- The list [1]
#eval cons 1 nil  -- The list [1]

#eval cons 1 (cons 2 (cons 3 nil))  -- The list [1, 2, 3]

#check cons "ab" (cons "xyz" nil)
#eval cons "ab" (cons "xyz" nil)

/-
  Note that we need to specify the type of the empty list `Nil` when using it without `Cons`.
  This is because `Nil` alone does not have enough information to determine the type of the list.
  However, once we use `Cons`, the type can be inferred from the head element.
-/

#check nil
#eval (nil : List Nat)  -- The empty list of natural numbers


-- Convenient notation for writing lists, just like the built-in list
scoped infixr:68 " :: " => cons
scoped notation "[]" => nil

#eval (1 :: 2 :: 3 :: 4 :: 5 :: 6 :: 7 :: 8 :: 9 :: 10 :: []) -- list from 1 to 10


/- ## Pattern Matching -/

/-
  We can use pattern matching to process lists. Let's first revisit a few non-recursive examples.
-/

def isEmpty (l : List α) : Bool :=
  match l with
  | nil => true
  | cons hd tl => false

/- We can use our custom notation and wildcards in pattern matching. -/
def isEmpty' (l : List α) : Bool :=
  match l with
  | [] => true
  | _ :: _ => false

/-
  It is common that functions can only produce a proper result for some inputs but not others.
  For example, if we want to retrieve the head element of a list, what should our function yield
  when the list is Nil?
-/

def head (l : List α) : α :=
  match l with
  | [] => sorry
  | hd :: _ => hd

/-
  There is no good answer for this case. Indeed, `head` is a partial function, which is problematic in functional programming.
  We can define a total function that retrieves the head element by exposing the partiallity in the return type:
-/


def List.head? (l : List α) : Option α :=
  match l with
  | [] => none
  | hd :: _ => some hd

def List.tail? (l : List α) : Option (List α) :=
  match l with
  | [] => none
  | _ :: tl => some tl


/- Test our basic pattern matching -/
def numbers : List Nat := 1 :: 2 :: 3 :: []

#assert numbers.head? == some 1
#assert numbers.tail? == some (2 :: 3 :: [])


/-
  Let's define functions to get the second and third elements of a list.
  We can use nested pattern matching, or we can use a single nested pattern.
-/

def List.second? (l : List α) : Option α :=
  match l with
  | [] => none
  | _ :: tl =>
    match tl with
    | [] => none
    | hd :: _ => some hd

def List.third? (l : List α) : Option α :=
  match l with
  | _ :: _ :: z :: _ => some z
  | _ => none

/-
  We can also match multiple elements at once.
  This is often more concise and easier to read.
  For example, here is a function that retrieves the first three elements of a list as a tuple.
-/

def List.firstThree? (l : List α) : Option (α × α × α) :=
  match l with
  | [] => none
  | _ :: [] => none
  | _ :: _ :: [] => none
  | x :: y :: z :: _ => some (x, y, z)

/-
  We can also match multiple values simultaneously, each with its own pattern.
  We write `match l1, l2 with ...` to indicate we are matching on two lists at once.
  Each case must then provide patterns for both lists.

  For example, here is a function that computes the logical exclusive or (XOR) of two booleans,
  and a function that checks if the heads of two lists are equal.
-/

def Bool.xor (b1 b2 : Bool) : Bool :=
  match b1, b2 with
  | true, true => false
  | true, false => true
  | false, true => true
  | false, false => false

def List.headsEqual? [BEq α] (l1 l2 : List α) : Bool :=
  match l1, l2 with
  | [] , [] => true
  | _ :: _, [] => false
  | [] , _ :: _ => false
  | x :: _, y :: _ => x == y



/- ## Structural Recursion for Lists -/

/-
  Now that we have pattern matching, we can define recursive functions on lists.
  Structural recursion means that the recursion follows the structure of the data type.
  For lists, this means we define a base case for the empty list and a recursive case for non-empty lists.
  Indeed, each of the following functions follows the same template.
-/

def List.length (l : List α) : Nat :=
  match l with
  | [] => 0                     -- Base case
  | _ :: tl => 1 + tl.length    -- Recursive case: combine current with result from tail

/-
  For binary operators on lists, it is common to name the parameters `xs` and `ys` to indicate
  that they are both lists. The head of the lists are often named `x` and `y` to indicate they
  are single elements. Here is an example of appending two lists together.
-/
def List.append (xs ys : List α) : List α :=
  match xs with
  | [] => ys                          -- Base case: [] + ys = ys
  | x :: xs => x :: xs.append ys  -- Recursive case: (x::xs) + ys = x::(xs + ys)

-- Provide `++` as an infix operator for list append by implementing the `Append` interface.
instance : Append (List α) where
  append := List.append

#assert numbers.length == 3

def moreNumbers : List Nat := 4 :: 5 :: []
#assert (numbers ++ moreNumbers) == (1 :: 2 :: 3 :: 4 :: 5 :: [])

/-
  Every recursive function follows the same template:
  - Base case: what to do with an empty list
  - Recursive case: how to combine the current head element with the result from the tail

  Here are a few more examples of structural recursion on lists.
-/

/- Sum the elements of the list. -/
def List.sum (list : List Nat) : Nat :=
  match list with
  | [] => 0
  | hd :: tl => hd + tl.sum

#assert numbers.sum == 6

/- Convert a list to a string representation with infix `::`. -/
def List.toString [ToString α] (l : List α) : String :=
  match l with
  | [] => "[]"
  | hd :: tl => ToString.toString hd ++ " :: " ++ tl.toString

/- Register our `toString` operation. -/
instance [ToString α] : Repr (List α) where
  reprPrec l _ := l.toString

#eval numbers


/- Pretty print a list with commas and brackets. -/
def List.separated [ToString α] (sep : String) (l : List α) : String :=  match l with
    | [] => ""
    | hd :: [] => (ToString.toString hd : String)
    | hd :: tl => (ToString.toString hd : String) ++ ", " ++ tl.separated sep
def List.prettyString [ToString α] (l : List α) : String :=
  "[" ++ l.separated ", " ++ "]"

instance [ToString α] : Repr (List α) where
  reprPrec l _ := l.prettyString

#eval numbers


/-
  Zipping of lists is a way to combine two lists into a single list of pairs.
  The resulting list contains pairs of elements from the input lists,
  where each pair consists of elements at the same position in the original lists.
  If the input lists are of different lengths, the resulting list will have
  the length of the shorter input list, discarding any extra elements from the longer list.

  Note that the `zip` function performs structural recursion on both input lists simultaneously.
-/
def List.zip (xs : List α) (ys : List β) : List (α × β) :=
  match xs, ys with
  | [], [] => []
  | x :: xs, y :: ys => (x, y) :: xs.zip ys
  | _ :: _, [] => []
  | [], _ :: _ => []

#eval List.zip (1 :: 2 :: 3 :: []) ("a" :: "b" :: "c" :: "d" :: [])

end MyList

/- ## Structural Recursion in General -/

/-
  Structural recursion is a powerful technique that allows us to define functions
  that operate on recursive data types in a clear and concise manner.
  The key idea is to follow the structure of the data type, defining base cases
  for the non-recursive constructors of the data and recursive cases that break down more
  complex forms into simpler ones.

  This pattern is not limited to lists; it can be applied to any recursive data type,
  such as trees, where we would define base cases for leaf nodes and recursive cases
  for internal nodes.

  By adhering to the principles of structural recursion, we can ensure that our functions
  are well-defined, total, and easy to reason about. This is probably one of the most important
  design patterns in functional programming.
-/

/-
  Natural numbers are another classic example of a recursive data type.
-/
namespace MyNat

inductive Nat where
  | zero
  | succ (n : Nat)
  deriving Repr, BEq

open Nat

def Nat.add (m n : Nat) : Nat :=
  match m with
  | zero => n                   -- Base case: 0 + n = n
  | succ m' => succ (m'.add n)  -- Recursive case: (m+1) + n = (m + n) + 1

def Nat.mul (m n : Nat) : Nat :=
  match m with
  | zero => zero                -- Base case: 0 * n = 0
  | succ m' => n.add (m'.mul n) -- Recursive case: (m+1) * n = n + (m * n)

def Nat.factorial (n : Nat) : Nat :=
  match n with
  | zero => succ zero                     -- Base case: 0! = 1
  | succ m => (succ m).mul (factorial m)  -- Recursive case: n! = n * (n-1)!

/- Convert from our Nat to the built-in Nat type. -/
def Nat.toNat (n : Nat) : _root_.Nat :=
  match n with
  | zero => 0
  | succ m => 1 + m.toNat

/- Convert from the built-in Nat type to our Nat type. -/
def fromNat (n : _root_.Nat) : Nat :=
  match n with
  | 0 => zero
  | n + 1 => succ (fromNat n)

/- Provide support for parsing and printing numeric literals. -/
instance : OfNat Nat n where
  ofNat := fromNat n
instance : Repr Nat where
  reprPrec n _ := toString n.toNat

def Nat.pow (m n : Nat) : Nat :=
  match n with
  | zero => succ zero              -- Base case: m^0 = 1
  | succ n' => m.mul (m.pow n')    -- Recursive case: m^(n+1) = m * m^n

#assert (Nat.pow 2 8).toNat == 256
#assert (Nat.pow 3 5).toNat == 243
#assert (Nat.pow 5 3).toNat == 125

end MyNat

/-
  We can also do simultaneous structural recursion on multiple data types.
  For example, the `take` function retrieves the first `n` elements from a list.
  It performs structural recursion on both the natural number `n` and the list.
-/
def take (n : Nat) (list :List α) : List α :=
  match n, list with
  | 0, _ => []                        -- Take 0 elements = empty list
  | _, [] => []                       -- Take from empty list = empty list
  | n + 1, x :: xs => x :: take n xs  -- Take n+1 = take first, then n more

#assert (take 2 (1 :: 2 :: 3 :: 4 :: [])) == (1 :: 2 :: [])


/-
  In general, a recursive data type can have any number of base cases and recursive cases.
  Each recursive case can involve any number of recursive calls, depending on the structure
  of the data type. The key is to ensure that each recursive call is made on a structurally smaller
  piece of data, which guarantees that the recursion will eventually reach a base case.

  For example, consider a route description with two base cases and three recursive cases.
-/

inductive Route where
  | destination (name : String)              -- Base case 1: destination reached
  | unreachable                              -- Base case 2: destination is unreachable
  | turn (direction : String) (rest : Route) -- Recursive case 1: a turn followed by the rest of the route
  | sequence (r1 : Route) (r2 : Route)       -- Recursive case 2: sequence of two routes
  | alternative (r1 : Route) (r2 : Route)    -- Recursive case 3: two alternative routes
  deriving Repr, BEq

def Route.turnCount (r : Route) : Nat :=
  match r with
  | destination _ => 0                                      -- Base case 1
  | unreachable => 0                                        -- Base case 2
  | turn _ rest => rest.turnCount + 1                       -- Recursive case 1
  | sequence r1 r2 => r1.turnCount + r2.turnCount           -- Recursive case 2
  | alternative r1 r2 => Nat.min r1.turnCount r2.turnCount  -- Recursive case 3



/- ## Generative Recursion -/

/-
  Structural recursion is a powerful technique, but it is not the only way to define recursive functions.
  Sometimes, we need to define functions that do not follow the structure of the data type directly.
  This is known as generative recursion.

  An example of generative recursion is the quicksort algorithm for sorting a list.
  Quicksort works by selecting a pivot element from the list and partitioning the other elements
  into two sublists according to whether they are less than or greater than the pivot.
  The sublists are then sorted recursively, and the sorted sublists are combined with the pivot
  to produce the final sorted list.
-/

partial def List.quicksort [Ord α] (list : List α) : List α :=
  match list with
  | nil => nil  -- Base case: an empty list is already sorted
  | pivot :: tail =>
    let (less, greaterEq) := tail.partition (fun x => (Ord.compare x pivot == Ordering.lt))
    less.quicksort ++ (pivot :: greaterEq.quicksort)  -- Combine the sorted sublists with the pivot

#assert ([].quicksort : List Nat) == []
#assert [3, -5, 9, 2, 5].quicksort == [-5, 2, 3, 5, 9]
#assert ([3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5].quicksort) == [1, 1, 2, 3, 3, 4, 5, 5, 5, 6, 9]

/-
  Why is `quicksort` generative recursion and not structural recursion?
  In structural recursion, each recursive call is made on a structural part of the original input.
  For lists, this means the recursive calls would be made on the tail of the list.
  In `quicksort`, however, the recursive calls are made on new lists (`less` and `greaterEq`)
  that are generated by partitioning the original list. These new lists are not direct structural parts
  of the original list, hence the recursion is generative.
-/

/-
  New concept: partial functions

  By default, Lean requires all functions to be total: they must terminate
  and be defined for all inputs. Indeed, the Lean compiler checks for totality
  and rejects functions that are not total. In particular, all functions
  we have seen and written in this course so far are total: they are guaranteed
  to terminate and yield a result for all possible inputs.

  We marked `quicksort` as `partial` because Lean cannot automatically prove its termination
  for all possible inputs. However, it will terminate for any finite list and we could prove
  this fact using more advanced techniques. By marking the function as `partial`, we
  are telling Lean to trust us that the function will terminate for the inputs we care about.
  This allows us to write more complex recursive functions that may not fit into the
  structural recursion framework.
-/


/-
  Another classic example of generative recursion is the Collatz function.
  The Collatz conjecture states that for any positive integer n, the sequence defined by:
    - If n is even, divide it by 2
    - If n is odd, multiply it by 3 and add 1
  will eventually reach 1.
  The Collatz function applies these rules recursively until it reaches 1. Whether the conjecture
  is true for all positive integers is still an open question in mathematics. So clearly, we
  cannot expect Lean to prove termination of this function for all inputs.
-/

partial def collatz (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | 1 => 1
  | _ =>
    if n % 2 == 0 then
      collatz (n / 2)
    else
      collatz (3 * n + 1)


/-
  As a final example of generative recursion, here is a breadth-first search (BFS) algorithm
  for traversing a graph. The graph is represented as a hash map from node IDs to lists of
  neighbor IDs. The BFS function takes a starting node and a set of visited nodes to avoid cycles.
  It recursively explores each unvisited neighbor, accumulating the visited nodes in a list.
-/

open Std

partial def bfs (graph : HashMap Nat (List Nat)) (queue : List Nat) (visited : HashSet Nat) (result : List Nat) : List Nat :=
  match queue with
  | [] => result
  | node :: rest =>
    if visited.contains node then
      bfs graph rest visited result
    else
      let neighbors := graph.getD node []
      let newVisited := visited.insert node
      let newQueue := rest ++ neighbors
      bfs graph newQueue newVisited (result ++ [node])

def graph : Std.HashMap Nat (List Nat) :=
  Std.HashMap.ofList [(1, [5, 3]), (2, [4]), (3, [1, 4, 5]), (4, []), (5, [6]), (6, [1, 2])]

#eval bfs graph [1] (Std.HashSet.ofList []) []
