import Testing.Assert

/-
# Type Classes

## Vector Operations
-/

-- 2D vector
structure Vec2 (T: Type) where
  x: T
  y: T
deriving BEq, Repr

-- 3D vector
structure Vec3 (T: Type) where
  x: T
  y: T
  z: T
deriving BEq, Repr

/-
### Addition
Implement `Add` for `Vec2` and `Vec3`.
Note that we require `Add T` to be able to add the components.
-/
instance [Add T] : Add (Vec2 T) where
  add v1 v2 :=
    -- SOLUTION
    Vec2.mk (v1.x + v2.x) (v1.y + v2.y)
    -- END

-- Now, add the whole instance yourself for `Vec3`.
-- SOLUTION:
instance [Add T] : Add (Vec3 T) where
  add v1 v2 :=
    Vec3.mk (v1.x + v2.x) (v1.y + v2.y) (v1.z + v2.z)
-- END

#assert ((Vec2.mk 1 2) + (Vec2.mk 3 4)) == Vec2.mk 4 6
#assert ((Vec2.mk 1.0 2.0) + (Vec2.mk 3.0 4.0)) == Vec2.mk 4.0 6.0
#assert ((Vec3.mk 1 2 3) + (Vec3.mk 4 5 6)) == Vec3.mk 5 7 9
#assert ((Vec3.mk 1.0 2.0 3.0) + (Vec3.mk 4.0 5.0 6.0)) == Vec3.mk 5.0 7.0 9.0

/-
### Sum
Add the missing instances to be able to sum a list of `Vec2` or `Vec3`.
Check the signature of `List.sum` to find out the required type class.
-/
-- SOLUTION:
instance [Zero T] : Zero (Vec2 T) where
  zero := Vec2.mk Zero.zero Zero.zero

instance [Zero T] : Zero (Vec3 T) where
  zero := Vec3.mk Zero.zero Zero.zero Zero.zero
-- END

#assert ([Vec2.mk 1.0 2.0, Vec2.mk 3.0 4.0, Vec2.mk 5.0 6.0].sum) == Vec2.mk 9.0 12.0
#assert (([]: List (Vec2 Nat)).sum) == Vec2.mk 0 0
#assert ([Vec3.mk 1.0 2.0 3.0, Vec3.mk 4.0 5.0 6.0, Vec3.mk 7.0 8.0 9.0].sum) == Vec3.mk 12.0 15.0 18.0
#assert (([]: List (Vec3 Nat)).sum) == Vec3.mk 0 0 0

/-
### Dot Product
Implement `Dot` for `Vec2`, `Vec3` and `List`.
In this context, think of a list as an n-dimensional vector.
`C` below represents a container wrapping an inner type `T`.
In `List Float`, `List` is the container `C` and the inner type `T` is `Float`.
-/
class Dot (C: Type -> Type) (T: Type) where
  dot: C T -> C T -> T

-- SOLUTION:
instance [Add T] [Mul T] : Dot Vec2 T where
  dot v1 v2 := v1.x * v2.x + v1.y * v2.y

instance [Add T] [Mul T] : Dot Vec3 T where
  dot v1 v2 := v1.x * v2.x + v1.y * v2.y + v1.z * v2.z

instance [Add T] [Mul T] [Zero T] : Dot List T where
  dot v1 v2 := v1.zip v2 |>.map (fun (x, y) => x * y) |>.sum
-- END

#assert (Dot.dot (Vec2.mk 1 2) (Vec2.mk 3 4)) == 11
#assert (Dot.dot (Vec2.mk 1.0 2.0) (Vec2.mk 3.0 0.0)) == 3.0
#assert (Dot.dot (Vec3.mk 1 2 3) (Vec3.mk 4 5 6)) == 32
#assert (Dot.dot (Vec3.mk 0.0 2.0 3.0) (Vec3.mk 4.0 5.0 6.0)) == 28.0
#assert (Dot.dot [1.0, 2.0, 3.0] [4.0, 5.0, 6.0]) == 32.0
#assert (Dot.dot [1, 2, 3, 0, 42, 1] [4, 5, 6, 42, 0, 1]) == 33

/-
### Type Conversion
We define the type class `Convert T U` for infallible conversions from a type `T` to `U`.
We will use it later for the Euclidian norm.
-/

class Convert (T U: Type) where
  convert: T -> U

-- Implement the conversion from `Nat` to `Float` using `Nat.toFloat`.
-- SOLUTION:
instance : Convert Nat Float where
  convert := Nat.toFloat
-- END

#assert ((Convert.convert 42): Float) == 42.0

-- Implement the "conversion" from any type `T` to itself.
-- SOLUTION:
instance : Convert T T where
  convert := id
-- END

#assert ((Convert.convert 42.0): Float) == 42.0
#assert ((Convert.convert "foo"): String) == "foo"

/-
### Euclidian Norm
The Euclidian norm is given by `sqrt(v * v)` (square root of the dot product of the vector with
itself).
Implement `Norm` for any container `C` wrapping an inner type `T` and implementing `Dot`.
You need `Convert` to convert the result of the dot product to a `Float` before using `Float.sqrt`.
-/
class Norm (T: Type) where
  norm: T -> Float

-- SOLUTION:
instance [Dot C T] [Convert T Float] : Norm (C T) where
  norm v := Float.sqrt (Convert.convert (Dot.dot v v))
-- END

#assert (Norm.norm (Vec2.mk 0 2)) == 2.0
#assert (Norm.norm (Vec2.mk 2.0 0.0)) == 2.0
#assert (Norm.norm (Vec3.mk 2.0 3.0 6.0)) == 7.0
#assert (Norm.norm (Vec2.mk 1.0 2.0)) == (Norm.norm (Vec3.mk 1 2 0))
#assert (Norm.norm [5.0, 4.0, 8.0, 4.0]) == 11.0
#assert (Norm.norm (Vec3.mk 1.0 2.0 3.0)) == (Norm.norm [1, 0, 2, 3, 0])


/-
## Iterators
The next exercises define an iterator API inspired by Rust's `Iterator` trait:
https://doc.rust-lang.org/stable/std/iter/trait.Iterator.html

The idea is to define how iteration over a type works by implementing a single function `next`
which returns the next element and advances the iterator.

We model this in Lean using the `Iterator` type class below. It is generic over the iterator type
`I` and the type of the element it returns `T`.
`next` takes an iterator and returns `some` with the new element and the advanced iterator if an
element exists. Otherwise, it returns `none` indicating that the iterator is exhausted.
-/

class Iterator (I T: Type) where
  next : I -> Option (T × I)

-- Iteration over a list
instance : Iterator (List T) T where
  next xs :=
    match xs with
    | x :: xs => some (x, xs)
    | [] => none

-- Return `true` if all elements satisfy the predicate `p`.
partial def all [Iterator I T] (p: T -> Bool) (iter: I) : Bool :=
  match Iterator.next iter with
  | some (x, iter') => if p x then all p iter' else false
  | none => true

#assert (([]: List Nat) |> all (fun x => x % 2 == 0)) == true
#assert ([42.0, 13.0] |> all (fun x => x == 42.0)) == false
#assert ([2, 4, 6] |> all (fun x => x % 2 == 0)) == true

-- Define a function `any` analogous to `all`. You need to mark it as `partial`.
-- Return `true` if at least one element stisfies the predicate `p`.
-- SOLUTION:
partial def any [Iterator I T] (p: T -> Bool) (iter: I) : Bool :=
  match Iterator.next iter with
  | some (x, iter) => p x || any p iter
  | none => false
-- END

#assert (([]: List Nat) |> any (fun x => x % 2 == 0)) == false
#assert ([42.0, 13.0] |> any (fun x => x == 42.0)) == true
#assert ([3, 5, 7] |> any (fun x => x % 2 == 0)) == false

/-
### Range
Since `all` and `any` are very similar to `List.all` and `List.any` provided by the `List` API,
you might be asking yourself, what is the benefit of iterators? They just seem to complicate
iteration over lists until now.
The benefit is that the iterator API can be used for anything that implements `Iterator`, not only
lists. For example, we can implement it for ranges without the overhead of creating a list for the
range first.

Implement `Iterator` for the type `Range` below. Make sure to advance the iterator!
Example: The iterator over `{ start := 2, exclusive_end := 5 }` should yield `2`, `3` and `4`.
-/

structure Range where
  start: Nat
  exclusive_end: Nat
deriving BEq, Repr

-- SOLUTION:
instance : Iterator Range Nat where
  next range :=
    if range.start >= range.exclusive_end then
      none
    else
      some (range.start, { range with start := range.start + 1 })
-- END

#assert ((Iterator.next (Range.mk 0 1)): Option (Nat × Range)) == some (0, Range.mk 1 1)
#assert ((Iterator.next (Range.mk 1 1)): Option (Nat × Range)) == none
#assert ((Iterator.next (Range.mk 42 1)): Option (Nat × Range)) == none

/-
### Collect
Write a function `collect` which takes an iterator and collects its elements into a list.
You need to mark it as `partial`.

Normally, you want to collect an iterator at the end of a pipeline (see examples later with `Map`
and `Filter`). But we need the function now for assertions.
-/

-- SOLUTION:
partial def collect [Iterator I T] (iter: I) : List T :=
  match Iterator.next iter with
  | some (x, iter) => x :: collect iter
  | none => []
-- END

#assert (([1, 2, 3] |> collect): List Nat) == [1, 2, 3]
#assert (((Range.mk 2 6) |> collect): List Nat) == [2, 3, 4, 5]
#assert (((Range.mk 42 13) |> collect): List Nat) == []
#assert (([42.0, 13.0] |> collect): List Float) == [42.0, 13.0]

/-
### Chain
Chaining two iterators creates a new iterator which returns the elements of the first iterator and
then those of the second one. You can chain more than two iterators by chaining with a chain, which
itself is also an iterator.

Implement `Iterator` for the type `Chain` below. Both iterators need to return the same type.
-/

structure Chain (I1 I2: Type) where
  iter1: I1
  iter2: I2

-- SOLUTION:
instance [Iterator I1 T] [Iterator I2 T] : Iterator (Chain I1 I2) T where
  next chain :=
    match Iterator.next chain.iter1 with
    | some (x, iter1) => some (x, { chain with iter1 })
    | none => match Iterator.next chain.iter2 with
              | some (x, iter2) => some (x, { chain with iter2 })
              | none => none
-- END

#assert ((Chain.mk (Range.mk 0 3) [42, 13] |> collect): List Nat) == [0, 1, 2, 42, 13]
#assert ((Chain.mk (Chain.mk (Range.mk 1 3) [42]) [13] |> collect): List Nat) == [1, 2, 42, 13]

/-
### Map
Define a type `Map` with a map function `T1 -> T2` as the *first* field and an iterator as the
*second* one. The order of the fields is important to be able to use the pipe `|>` operator.
The iterator should return the type `T1` to be mapped to `T2`.
Then, implement `Iterator` for `Map` by mapping each element before returning it.
-/

-- SOLUTION:
structure Map (I T1 T2: Type) where
  f: T1 -> T2
  iter: I

instance [Iterator I T1] : Iterator (Map I T1 T2) T2 where
  next map :=
    match Iterator.next map.iter with
    | some (x, iter) => some (map.f x, { map with iter })
    | none => none
-- END

#assert ((
  Range.mk 2 5
  |> Map.mk (fun (x: Nat) => x * x)
  |> collect): List Nat) == [4, 9, 16]


/-
### Filter
Analogous to `Map`, we want to define a `Filter` iterator.
The implementation of `Iterator.next` for `Filter` requires recursion and the function needs to be
marked as `partial`. To be able to implement it in Lean, we will implement the iteration logic in
`Filter.next` and call it in `Iterator.next`.
-/

structure Filter (I T: Type) where
  p: T -> Bool
  iter: I

partial def Filter.next [Iterator I T] (filter: Filter I T) : Option (T × (Filter I T)) :=
  -- SOLUTION
  match Iterator.next filter.iter with
  | some (x, iter) => if filter.p x then
                        some (x, { filter with iter })
                      else
                        { filter with iter }.next
  | none => none
  -- END

instance [Iterator I T] : Iterator (Filter I T) T where
  next := Filter.next

/-
The assertion below is a good example of an iterator pipeline. It is similar to pipelines over
`List`, but the iterator API is much more powerful since it is not restricted to lists.
Even when applied on lists, iterators are more efficient since they don't have the overhead of
creating an intermediate list. For example, `List.filter` and `List.map` return a new list to be
consumed by the next function. Iterators collect only once at the end of the pipeline.
-/
#assert ((
  Range.mk 2 7
  |> Filter.mk (fun (x: Nat) => x % 2 == 0)
  |> Map.mk (fun (x: Nat) => x + 1)
  |> collect): List Nat) == [3, 5, 7]

/-
# Encapsulation

## Date
Define a `Date` type with the fields `day`, `month` and `year` as `Nat`.
Since the day and month can't be arbitrary natural numbers, mark the default constructor as
`private` to define our own constructor with validation.
Add `deriving BEq, Repr` to the end of the type definition for the assertions later.

Note: To test that the default constructor can't be used by users, we need to try to access it from
a different file. See the example from the lecture. Don't test it for the exercises.
-/

-- SOLUTION:
structure Date where
  private mk ::
  day: Nat
  month: Nat
  year: Nat
deriving BEq, Repr
-- END

/-
Return a `Date` with `day`, `month` and `year` if `day <= 31` and `month <= 12`.
Obviously, this validation is not complete since not every month has 31 days. But we want to keep
things simple and not distract away from the main idea of encapsulation.
-/
def Date.mk? (day: Nat) (month: Nat) (year: Nat) : Option Date :=
  -- SOLUTION
  if day <= 31 && month <= 12 then
    some { day, month, year }
  else
    none
  -- END

#assert (Date.mk? 32 1 2000) == none
#assert (Date.mk? 1 13 2000) == none
#assert (Date.mk? 1 1 2000) == some { day := 1, month := 1, year := 2000 }

/-
## Enumerate
This exercise is about a final iterator with a field that should be hidden from users.
Define the type `Enumerate` with a counter and an iterator as fields.
Name the default constructor `mk'` and mark it as `private`.
Define a constructor `Enumerate.mk` which takes an iterator and returns `Enumerate` with the
counter set to 0.
Then, implement `Iterator` for `Enumerate` returning `Nat × T` where `Nat` is the number of the
element of type `T` returned by the inner iterator.
Example: Iterating over `Enumerate` with `[1, 3, 5]` should yield `(0, 1)`, `(1, 3)` and `(2, 5)`.
-/

-- SOLUTION:
structure Enumerate (I: Type) where
  private mk' ::
  counter: Nat
  iter: I

def Enumerate.mk (iter: I) : Enumerate I :=
  Enumerate.mk' 0 iter

instance [Iterator I T] : Iterator (Enumerate I) (Nat × T) where
  next enumerate :=
    match Iterator.next enumerate.iter with
    | some (x, iter) => some ((enumerate.counter, x), { iter, counter := enumerate.counter + 1 })
    | none => none
-- END

#assert ((
  Chain.mk (Range.mk 0 3) [42, 13]
  |> Enumerate.mk
  |> collect): List (Nat × Nat)) == [(0, 0), (1, 1), (2, 2), (3, 42), (4, 13)]
