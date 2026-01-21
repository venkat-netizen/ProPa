/- # Higher-Order Functions -/

import Testing

/-
  Higher-order functions are functions that take other functions as arguments
  or return functions as results. They enable powerful abstractions and code
  reuse in functional programming. In this file, we explore some higher-order
  functions for lists and trees.
-/

/- ## Higher-Order Functions for Lists -/

section Lists

/- Compute the hash codes for a list of strings. -/
def List.hashCodes (lst : List String) : List UInt64 :=
  match lst with
  | [] => []
  | hd :: tl => hd.hash :: tl.hashCodes

/- Negate a list of booleans. -/
def List.negate (lst : List Bool) : List Bool :=
  match lst with
  | [] => []
  | hd :: tl => (!hd) :: tl.negate

/- Round a list of floats. -/
def List.round (lst : List Float) : List Float :=
  match lst with
  | [] => []
  | hd :: tl => hd.round :: tl.round

/-
  These functions share a common pattern: they process each element of the list
  by applying a specific operation (hashing, negation, rounding) and constructing
  a new list with the results. We can factor out this common pattern into a
  higher-order function `List.map`.

  `List.map` takes a function `f` and a list `lst`, applies `f` to each
  element of `lst`, and returns a new list with the results.

  (We name it `List.mymap` to avoid conflict with the built-in `List.map`.)
-/

def List.mymap (f : α → β) (lst : List α) : List β :=
  match lst with
  | [] => []
  | hd :: tl => f hd :: tl.mymap f

/-
  We can now redefine our previous functions using `List.mymap` by choosing
  the appropriate function `f` to apply to each element.
-/

def Lists.hashCodes' := List.mymap String.hash
def Lists.round' := List.mymap Float.round
def Lists.negate' := List.mymap (!·)

#assert (List.hashCodes ["hello", "world", "!"])
     == (Lists.hashCodes' ["hello", "world", "!"])
#assert (List.round [1.2, 3.5, 4.7])
     == (Lists.round' [1.2, 3.5, 4.7])
#assert (List.negate [true, false, true])
     == (Lists.negate' [true, false, true])


/-
  The map function is just one example of a higher-order function that generalizes
  a common pattern of computation over lists. Other higher-order functions include
  `filter` and `zipWith`.
-/

/- Computes the even numbers in a list -/
def List.evenNumbers (lst : List Int) : List Int :=
  match lst with
  | [] => []
  | hd :: tl =>
    if hd % 2 == 0 then
      hd :: tl.evenNumbers
    else
      tl.evenNumbers

/- Computes the non-empty strings in a list -/
def List.nonEmptyStrings (lst : List String) : List String :=
  match lst with
  | [] => []
  | hd :: tl =>
    if hd != "" then
      hd :: tl.nonEmptyStrings
    else
      tl.nonEmptyStrings

/-
  We can generalize the filtering pattern into a higher-order function `List.filter`.

  `List.filter` takes a predicate function `p` and a list `lst`, and returns a new
  list containing only the elements of `lst` that satisfy the predicate `p`.
-/

def List.myfilter (p : α → Bool) (lst : List α) : List α :=
  match lst with
  | [] => []
  | hd :: tl =>
    if p hd then
      hd :: tl.myfilter p
    else
      tl.myfilter p

#assert (List.evenNumbers [1, 2, 3, 4, 5, 6])
     == (List.myfilter (fun x => x % 2 == 0) [1, 2, 3, 4, 5, 6])
#assert (List.nonEmptyStrings ["hello", "", "world", ""])
     == (List.myfilter (fun s => s != "") ["hello", "", "world", ""])



def List.addAll (lst1 : List Int) (lst2 : List Float) : List Float :=
  match lst1, lst2 with
  | [], _ => []
  | _, [] => []
  | hd1 :: tl1, hd2 :: tl2 =>
    (Float.ofInt hd1 + hd2) :: tl1.addAll tl2

/-
  We can generalize the zipping and combining pattern into a higher-order function `List.zipWith`.

  `List.zipWith` takes a binary function `f` and two lists `lst1` and `lst2`, and
  returns a new list by applying `f` to corresponding elements from `lst1` and `lst2`.
-/

def List.myzipWith (f : α → β → γ) (lst1 : List α) (lst2 : List β) : List γ :=
  match lst1, lst2 with
  | [], _ => []
  | _, [] => []
  | hd1 :: tl1, hd2 :: tl2 =>
    f hd1 hd2 :: tl1.myzipWith f tl2

#assert (List.addAll [1, 2, 3, 4] [9.1, 2.2, 8.11])
     == (List.myzipWith (fun x y => Float.ofInt x + y) [1, 2, 3, 4] [9.1, 2.2, 8.11])

end Lists


/- ## Higher-Order Functions for Trees -/

section Trees

inductive BinaryTree (α : Type) where
| empty
| leaf (elem : α)
| node (left : BinaryTree α) (right : BinaryTree α)

open BinaryTree

def BinaryTree.toString [ToString α] : BinaryTree α → String
  | empty => "∅"
  | leaf x => ToString.toString x
  | node left right =>
    "[" ++ left.toString ++ ", " ++ right.toString ++ "]"

instance [ToString α] : Repr (BinaryTree α) where
  reprPrec tree _ := tree.toString

def BinaryTree.map (f : α → β) (tree : BinaryTree α) : BinaryTree β :=
  match tree with
  | empty => empty
  | leaf x => leaf (f x)
  | node left right => node (left.map f) (right.map f)

def BinaryTree.filter (p : α → Bool) (tree : BinaryTree α) : BinaryTree α :=
  match tree with
  | empty => empty
  | leaf x =>
    if p x then
      leaf x
    else
      empty
  | node left right => node (left.filter p) (right.filter p)

def BinaryTree.zipWith (f : α → β → γ) (tree1 : BinaryTree α) (tree2 : BinaryTree β) : BinaryTree γ :=
  match tree1, tree2 with
  | empty, _ => empty
  | _, empty => empty
  | leaf x1, leaf x2 => leaf (f x1 x2)
  | node l1 r1, node l2 r2 => node (l1.zipWith f l2) (r1.zipWith f r2)
  | _, _ => empty  -- Handle mismatched structures by returning empty


def exampleTree := node (node (leaf 1) (leaf 2)) (node (node (leaf 3) (leaf 4)) (node (leaf 5) empty))

#eval exampleTree
#eval exampleTree.map (fun x => x * 10)

def aString := "hello_world"
#eval exampleTree.map (fun x => aString |>.drop x |>.take x)

#eval exampleTree.filter (fun x => x % 2 == 0)
#eval exampleTree.filter (fun x => x > 2)

#eval BinaryTree.zipWith (fun x y => x + y) exampleTree exampleTree
#eval BinaryTree.zipWith (fun x y => ToString.toString x ++ ": " ++ y)
  (exampleTree.map fun x => x * x)
  (exampleTree.map (fun x => aString |>.drop x |>.take x |>.toString))

/-
  The implementations of `map`, `filter`, and `zipWith` for binary trees
  follow the same recursive structure as the tree itself. Each function
  processes the tree by matching on its constructors and applying the
  appropriate operation at each node.
-/

end Trees

/-
  The power of higher-order functions lies in their ability to abstract
  common patterns of computation, allowing us to write more concise,
  reusable, and expressive code. By leveraging higher-order functions,
  we can build complex operations on data structures like lists and trees
  in a modular and elegant way.

  However, higher-order functions are not limited to lists and trees; they can
  be defined for a wide variety of data types, including your own user-defined
  types. The key is to identify the common patterns of computation and
  encapsulate them in higher-order functions that can be reused.
-/


/- ## Fold: The Universal Pattern for Algebraic Data Types -/


section Folds

/- Computes the sum of a list of natural numbers -/
def List.mysum (lst : List Int) : Int :=
  match lst with
  | [] => 0
  | hd :: tl => hd + tl.mysum

/- Computes a single hash for a list of elements -/
def List.hash [Hashable α] (lst : List α) : UInt64 :=
  match lst with
  | [] => 12345678
  | hd :: tl => mixHash (Hashable.hash hd) tl.hash

/- Another complex example -/
def List.mypartition (p : α → Bool) (lst : List α) : List α × List α :=
  match lst with
  | [] => ([], [])
  | hd :: tl =>
    let (ts, fs) := tl.mypartition p
    if p hd then (hd :: ts, fs) else (ts, hd :: fs)

/-
  All these functions share a common recursive pattern: they process each
  element of the list and combine results from the tail recursively. We can
  abstract this pattern into a higher-order function called `fold`.

  `List.fold` takes two parameters:
  - `init`: the base case value for the empty list
  - `combine`: a function that combines the current head element with the
    result of folding the tail

  It processes the list by applying `combine` at each step, starting from
  `init` for the empty list.
-/

def List.fold (init : β) (combine : α → β → β) (lst : List α) : β :=
  match lst with
  | [] => init
  | hd :: tl => combine hd (tl.fold init combine)

/-
  By using `List.fold`, we can express our functions in a more concise and
  uniform way, highlighting the common pattern of recursion and accumulation.
  Specifically, none of the following functions needs to explicitly recurse
  over the list; they just specify how to combine elements and what the base
  case is.
-/

def List.mysum' := List.fold 0 Int.add
def List.hash' [Hashable α] :=
  List.fold
    12345678
    (fun (x : α) acc => mixHash (Hashable.hash x) acc)
def List.mypartition' (p : α → Bool) :=
  List.fold
    ([], [])
    (fun x (ts, fs) => if p x then (x :: ts, fs) else (ts, x :: fs))

#assert (List.mysum [1, 2, 3, 4, 5])
     == (List.mysum' [1, 2, 3, 4, 5])
#assert (List.hash ["a", "b", "c"])
     == (List.hash' ["a", "b", "c"])
#assert (List.mypartition (fun x => x % 2 == 0) [1, 2, 3, 4, 5])
     == (List.mypartition' (fun x => x % 2 == 0) [1, 2, 3, 4, 5])

/-
  Fold is a powerful abstraction that captures the essence of structural
  recursion over algebraic data types. It allows us to define a wide range
  of functions in a uniform way, focusing on the combination logic rather
  than the recursion mechanics.

  One way to think about fold is that it "folds" the data structure
  into a single value by systematically replacing its constructors
  with functions that combine values. Thus, a list
      cons 1 (cons 2 (cons 3 []))
  becomes
      combine 1 (combine 2 (combine 3 init))
  when folded.
-/

/- ## Deriving the Fold Function -/

/-
  The definition of the fold function may seem magical. Even the type signature
  appears to be ad hoc.
-/

#check List.fold

/-
  However, the definition of fold is not magical at all; it actually follows
  a systematic pattern based on the constructors of the data type.

  The fold function for any algebraic data type can be mechanically derived
  from its constructors by following these steps:

  1. List each constructor's type signature.
  2. In the constructor type, replace every occurrence of the original type
     with a fresh type β (the result type of the fold).
  3. The fold function takes all these functions as parameters and returns β.

  This process works for every algebraic data type without exceptions.
-/

/-
  For example, let's derive the fold function for lists.
  Applying the steps:
    1. List the constructors:
       - nil  : List α
       - cons : α → List α → List α
    2. Replace List α with β:
       - nil  becomes fnil : β
       - cons becomes fcons : α → β → β
    3. The fold function takes fnil and fcons as parameters and returns β.

  Thus, we get:
      def List.fold (fnil : β) (fcons : α → β → β) (list : List α) : β

  Now, to derive the body of a fold function, we follow the same recursive structure
  as the data type itself. We match on the data type and use the provided functions
  to handle each constructor case, recursively folding the substructures.
-/

/-
  Let's derive the fold function for binary trees.

      inductive BinaryTree (α : Type) where
      | empty
      | leaf (elem : α)
      | node (left : BinaryTree α) (right : BinaryTree α)

  Applying the steps:
    1. List the constructors:
       - empty : BinaryTree α
       - leaf  : α → BinaryTree α
       - node  : BinaryTree α → BinaryTree α → BinaryTree α
    2. Replace BinaryTree α with β:
       - empty becomes fempty : β
       - leaf  becomes fleaf  : α → β
       - node  becomes fnode  : β → β → β
    3. The fold function takes fempty, fleaf, and fnode as parameters and returns β.

  Thus, we get:
      def BinaryTree.fold (fempty : β) (fleaf : α → β) (fnode : β → β → β) (tree : BinaryTree α) : β

  The body of the fold function follows the recursive structure of the tree,
  matching on each constructor and applying the provided functions accordingly.
-/

def BinaryTree.fold (fempty : β) (fleaf : α → β) (fnode : β → β → β) (tree : BinaryTree α) : β :=
  match tree with
  | empty => fempty
  | leaf x => fleaf x
  | node left right => fnode (left.fold fempty fleaf fnode) (right.fold fempty fleaf fnode)

/- Compute the height of a binary tree -/
def BinaryTree.height (tree : BinaryTree α) : Nat :=
  tree.fold 0 (fun _ => 1) (fun l r => 1 + Nat.max l r)

/- Scaffold a tree: retain the structure but replace each leaf with an empty tree -/
def BinaryTree.scaffold (tree : BinaryTree α) : BinaryTree α :=
  tree.fold empty (fun _ => empty) (fun l r => node l r)


/-
  Let's derive the fold function for a more complex data type:
  The `Route` data type from last week representing navigation routes.
-/

inductive Route' where
  | destination (name : String)              -- Base case 1: destination reached
  | unreachable                              -- Base case 2: destination is unreachable
  | turn (direction : String) (rest : Route') -- Recursive case 1: a turn followed by the rest of the route
  | sequence (r1 : Route') (r2 : Route')       -- Recursive case 2: sequence of two routes
  | alternative (r1 : Route') (r2 : Route')    -- Recursive case 3: two alternative routes
  deriving Repr, BEq

def Route'.fold
  (fdestination : String → β)
  (funreachable : β)
  (fturn : String → β → β)
  (fsequence : β → β → β)
  (falternative : β → β → β)
  (route : Route') : β :=
  match route with
  | .destination name => fdestination name
  | .unreachable => funreachable
  | .turn direction rest => fturn direction (rest.fold fdestination funreachable fturn fsequence falternative)
  | .sequence r1 r2 =>
    fsequence
      (r1.fold fdestination funreachable fturn fsequence falternative)
      (r2.fold fdestination funreachable fturn fsequence falternative)
  | .alternative r1 r2 =>
    falternative
      (r1.fold fdestination funreachable fturn fsequence falternative)
      (r2.fold fdestination funreachable fturn fsequence falternative)

def Route'.countTurns (route : Route') : Nat :=
  route.fold
    (fun _ => 0)
    0
    (fun _ acc => 1 + acc)
    (fun l r => l + r)
    (fun l r => Nat.min l r)

end Folds



/- ## Lambdas = anonymous functions = first-class functions -/

section Lambda

/-
  In programming, lambdas allow us to define anonymous functions. In contrast
  to a definition, a lambda is an expression: it can be used directly in other
  expressions, passed as an argument to functions, or returned as a result. For
  example, we can use a lambda to define an addition function and then apply it
  twice:
-/
def plus3 (x y z : Nat) :=
  let f := fun x y => x + y
  f (f x y) z

/-
  Without a lambda, we need to lift the function to a definition:
-/
def plus (x y : Nat) : Nat := x + y
def plus3_ (x y z : Nat) : Nat := plus (plus x y) z

/-
  Here is a more involved example: We define a helper function that resolves an address
  to a value in memory, and then we use it to add two values from memory. To resolve
  the addresses, we need to take into account the base address and the word size.
-/
def addFromMemory (memory : Array UInt32) (base x y : Nat) (wordSize : Nat) : UInt32 :=
  let read := fun a => memory[base + wordSize * a]!
  read x + read y

/-
  Without a lambda, we would need to define `read` as a separate function, which
  requires passing `memory`, `base`, and `wordSize` as additional parameters:
-/
def readFromMemory (memory : Array UInt32) (base wordSize a : Nat) : UInt32 :=
  memory[base + wordSize * a]!

/-
  It is important to note that lambdas produce values, not definitions. This means
  lambdas can be assigned to local variables (e.g., `let read := ...`), passed as arguments
  (e.g., in our examples of `BinaryTree.fold`), can be returned from functions, and stored
  in data structures. This flexibility allows for powerful abstractions and higher-order
  programming techniques. In contrast, definitions introduce named entities in the global scope
  and cannot be treated as first-class values.

  Note that in Lean, the following are equivalent:
   - `let read = fun x => ...`
   - `let read = λ x => ...`
   - `let read x := ...`
  They all assign a lambda value to the local variable `read`.

  Here is another example: We can define a structure that holds a collection of utility functions,
  such as hashing, encryption, and decryption. Rather than passing the configuration parameters around,
  we can instead construct instances of the utility functions once and then use them as needed.
-/

def hashFunction (config : String) : String → UInt64 :=
  if config == "simple" then
    fun s => s.length.toUInt64
  else
    fun s => s.hash
def encryptFunction (key : String) : String → List Char :=
  fun s => (s.toList ++ key.toList).reverse
def decryptFunction (key : String) : List Char → String :=
  fun s => s.drop (key.length) |>.reverse.toString
structure Utilities where
  hashFunc : String → UInt64
  encryptFunc : String → List Char
  decryptFunc : List Char → String

def myUtilities (privateKey : String) : Utilities :=
  {
    hashFunc := hashFunction "complex",
    encryptFunc := encryptFunction privateKey,
    decryptFunc := decryptFunction privateKey
  }


end Lambda
