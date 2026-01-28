import Std.Data.HashSet

/- # Modularity -/

/-
  The modular construction of software systems is a key enabler for building
  complex applications. By breaking down a system into smaller, manageable,
  and interchangeable components, we can enhance maintainability, scalability,
  and collaboration among developers. Functional programming languages provide
  powerful tools for achieving modularity. Specifically, we will see how interfaces
  enable us to define extensible data types and generic algorithms. And we will
  see how module systems support encapsulation and information hiding.
-/


/- ## Data Abstraction -/

/-
  We have seen how inductive data types allow us to define custom data structures.
  However, as our applications grow in complexity, we often need to define
  data types that can be extended or modified without changing existing code.
  Inductive types in this regard. For example, consider the following scenario:
-/

inductive BuildingA
| office (campus : String) (name : String) (address : String) (numFloors : Nat) (numOffices : Nat) (parkingSpaces : Nat)
| lecture (campus : String) (name : String) (address : String) (numFloors : Nat) (numLectureHalls : Nat) (hasCafeteria : Bool)

def BuildingA.campus (building : BuildingA) : String :=
  match building with
  | BuildingA.office campus _ _ _ _ _ => campus
  | BuildingA.lecture campus _ _ _ _ _ => campus

/-
  This data type defines two kinds of buildings: office buildings and lecture buildings.
  Now, suppose we want to add `laboratory` as a new type of building.

      | laboratory (campus : String) (name : String) (address : String) (numFloors : Nat) (numLabs : Nat) (safetyLevel : String) (hasFumeHoods : Bool)

  To do so, we need to change the definition of `BuildingA` as well as any functions that
  operate on it, such as `BuildingA.campus`. Consequently, adding `laboratory` is a breaking
  change.

  Of course, we cannot hope to extend an existing implementation if we did not anticipate
  the need for extensibility in the first place. That is why software design is important:
  to foresee potential changes and design for flexibility where required. If we had known
  that we would need to add new building types in the future, how could we have designed
  our data types differently?

  One solution is to use interfaces to abstract over the building types. In functional programming,
  interfaces usually occur in the form of "type classes". A type class is a way to define
  a set of operations that can be performed on a type, without specifying the concrete implementation.
  For example, we can define a `Building` interface as follows:
-/

class Building (b : Type) where
  campus : b → String
  name : b → String
  address : b → String
  numFloors : b → Nat

/-
  Each type class must take a type parameter, here `b`. The type class then defines a set of operations
  that can be performed on values of type `b`. In this case, the `Building` type class defines four operations:
  `campus`, `name`, `address`, and `numFloors`. Any type that implements the `Building` type class
  must provide concrete implementations for these operations. And converesely, we can invoke these operations
  on any type that is an instance of the `Building` type class. Indeed, we can check that the `campus` operation
  has the expected type:
-/

#check Building.campus

/-
  This signature tells us that `Building.campus` is a function that takes a value of type `b`
  and yields a `String`, provided that there is an implementation (here called `self`) of `Building`
  for the type `b`. We say that `b` is an instance of the `Building` type class if such an
  implementation exists.

  If we try to use an operation from a type class, the type checker will try to find an implementation
  of the type class for the given type.  For example, consider the following expression:
-/

-- uncomment to see the error
-- #check Building.campus "Mensa"

/-
  Here, we are trying to invoke `Building.campus` on a `String`. However, there is no implementation
  of the `Building` type class for `String`, so the type checker will raise an error, complaining that
  it cannot find an instance of `Building String`.
-/

/-
  To make a type an instance of a type class, we need to provide an implementation for the operations
  defined in the type class. For example, we can define two separate structures for office buildings
  and lecture buildings, and implement an instance of `Building` for each of them:
-/

structure OfficeBuilding where
  campus : String
  name : String
  visitorAddress : String
  postAddress : String
  numFloors : Nat
  numOffices : Nat
  parkingSpaces : Nat

instance : Building OfficeBuilding where
  campus b := b.campus
  name b := b.name
  address b := b.visitorAddress
  numFloors b := b.numFloors


structure LectureBuilding where
  campus : String
  name : String
  address : String
  numFloors : Nat
  numLectureHalls : Nat
  hasCafeteria : Bool

instance : Building LectureBuilding where
  campus b := b.campus
  name b := s! "{b.campus}:{b.name}"
  address b := b.address
  numFloors b := b.numFloors

/-
  Now, both `OfficeBuilding` and `LectureBuilding` are instances of the `Building` type class.
  We can now define functions that operate on any building type, without knowing the concrete
  definition. This enables code reuse across different building types. For example, we can define
  a function that prints the building information.
-/

def printBuildingInfo [Building build] (b : build) : String :=
  let campus := Building.campus b
  let name := Building.name b
  let address := Building.address b
  let floors := Building.numFloors b
  s! "Building Info:\nCampus: {campus}\nName: {name}\nAddress: {address}\nNumber of Floors: {floors}"

#eval OfficeBuilding.mk "North" "Admin Building" "123 Admin St." "PO Box 456" 5 100 50
      |> printBuildingInfo

#eval LectureBuilding.mk "South" "Science Hall" "456 Science Rd." 4 10 true
      |> printBuildingInfo

/-
  The key advantage of using type class for data abstraction is that we can easily extend
  our system with new building types without modifying existing code. For example, we can
  define a new `LaboratoryBuilding` type and implement the `Building` interface for it
-/

structure LaboratoryBuilding where
  campus : String
  name : String
  address : String
  numFloors : Nat
  numLabs : Nat
  safetyLevel : String
  hasFumeHoods : Bool

instance : Building LaboratoryBuilding where
  campus _ := "Redacted"
  name b := b.name
  address _ := "Redacted"
  numFloors _ := 0

/-
  Previous code is compatible with our new building type. We can use `printBuildingInfo`
  on `LaboratoryBuilding` instances without any changes:
-/

#eval LaboratoryBuilding.mk "North" "Chemistry Lab" "789 Lab Ave." 3 15 "High" true
      |> printBuildingInfo

/-
  In functional programming, we say that type classes provide "ad-hoc polymorphism",
  because they allow us to define generic operations that can work with different types, as long
  as they implement the required interface. This is in contrast to "parametric polymorphism", where
  functions can operate on any type uniformly, without type-specific behavior. For example,
  `List.length : List α → Nat` works for the same way for any type `α`. This is different for
  `Building.campus [Building b] : b → String` which behaves differently for each type `b`
  because it relies on the instance definition. For example, `Building.campus LaboratoryBuilding` always
  yields "Redacted", whereas `Building.campus OfficeBuilding` returns the actual campus name.
-/


/- ## Behavioral abstraction -/

/-
  Above, we have used type classes to define extensible data types and functions that
  operate on them. But type classes can also be used to abstract from operations that a
  type should support. For example, consider the following `Serializable` interface:
-/

class Serializable (α : Type) where
  serialize : α → ByteArray
  deserialize : ByteArray → Option α

/-
  This interface defines two operations: `serialize`, which converts a value of type `α`
  into a `ByteArray`, and `deserialize`, which converts a `ByteArray` back into a value
  of type `α`, if possible.

  We can implement this interface for different types. For example, we can implement
  `Serializable` for `Nat` and `String`:
-/

instance : Serializable Nat where
  serialize n := ByteArray.mk (Array.singleton n.toUInt8)
  deserialize ar :=
    if ar.size != 1 then none
    else some (ar[0]!.toNat)

instance : Serializable String where
  serialize s := s.toUTF8
  deserialize ar := String.fromUTF8? ar

#eval Serializable.serialize (42 : Nat)
#eval (Serializable.deserialize (ByteArray.mk #[42]) : Option Nat)
#eval (Serializable.deserialize (ByteArray.mk #[42, 44]) : Option Nat)

#eval Serializable.serialize "Hello, Lean!"
#eval Serializable.serialize "Hello, Lean!▵"
#eval (Serializable.deserialize (Serializable.serialize "Hello, Lean" ) : Option String)
#eval (Serializable.deserialize (ByteArray.mk #[72, 101, 108, 108, 111, 10]) : Option String)
#eval (Serializable.deserialize (ByteArray.mk #[72, 101, 108, 108, 111, 254]) : Option String)

/-
  Behavioral abstraction via type classes is a very powerful technique in functional programming.
  It allows us to define programs that can work with any type that implements the required interfaces.
  For example, we can build a distributed programming library that works with any data structure that
  is `Serializable`, without knowing the concrete types in advance. The library can serialize data before
  sending it over the network, and deserialize it upon receipt.
-/

namespace Network

/- All subsequent definitions in this namespace have an implicit `Serializable α` constraint. -/
variable {α} [Serializable α]

def send (data : α) : String :=
  let ar := Serializable.serialize data
  let _ := ar -- simulate sending byte array over network
  "ok"

def receive [Inhabited α] : α :=
  let ar := sorry -- simulate receiving byte array from network
  match Serializable.deserialize ar with
  | none => panic! "Received corrupted data"
  | some data => data

end Network

/-
  We have seen quite a few examples of behavioral abstraction in the course so far,
  including `Eq`, `Ord`, `Hashable`, and `ToString`. They quite closely correspond
  to interfaces in object-oriented programming, where interfaces define methods that
  a class must implement. Type classes in functional programming provide similar
  capabilities. For example, we can define type classes that model interfaces
  for data structures like queues:
-/

class Queue (q : Type → Type) where
  empty : q α
  isEmpty : q α → Bool
  enqueue : q α → α → q α
  dequeue? : q α → Option (α × q α)

/-
  This type class has a higher-order type parameter `q : Type → Type`. This means that `q`
  must be applied to another type `α` to produce a concrete type `q α`. Therefore, `q` abstracts
  over type constructors such as `List` or `Array`, or any other collection type. However,
  the collection is only a `Queue` if it implements the required operations: `empty`, `isEmpty`,
  `enqueue`, and `dequeue?`.

  Before we look at concrete instances of `Queue`, let's first see an example of an algorithm
  built on top of the `Queue` interface. A classic example is the breadth-first search (BFS)
  algorithm for traversing graphs. The BFS algorithm explores the neighbor nodes at the present
  depth prior to moving on to nodes at the next depth level. It uses a queue to keep track of
  nodes to visit.
-/

def Queue.singleton [Queue q] (x : α) : q α :=
  Queue.enqueue Queue.empty x

partial def bfsWithQueue (q : Type → Type) (α : Type) [Queue q] [BEq α] [Hashable α] (start : α) (neighbors : α → List α) : List α :=
  let rec loop (queue : q α) (visited : Std.HashSet α) (result : List α) :=
    if Queue.isEmpty queue then
      result.reverse
    else
      match Queue.dequeue? queue with
      | none => result.reverse
      | some (node, q') =>
        if visited.contains node then
          loop q' visited result
        else
          let newVisited := visited.insert node
          let newNeighbors := neighbors node
          let newQueue := newNeighbors.foldl Queue.enqueue q'
          loop newQueue newVisited (node :: result)
  loop (Queue.singleton start) (Std.HashSet.emptyWithCapacity 16) []


/-
  Now, we can implement different instances of the `Queue` interface.
  Let's start with a simple list-based queue:
-/

instance List.Queue : Queue List where
  empty := []
  isEmpty q := q.isEmpty
  enqueue q x := q ++ [x]
  dequeue? q :=
    match q with
    | [] => none
    | x :: xs => some (x, xs)

partial def bfs_list [BEq α] [Hashable α] := bfsWithQueue List α

/-
  The implementation of `Queue` for `List` is straightforward. However, note that
  the `enqueue` operation is inefficient, as it requires traversing the entire list
  to append an element at the end. This results in an overall time complexity of O(n)
  for each enqueue operation. Consequently, using `List` as a queue leads to an inefficient
  BFS implementation.

  In imperative programming, we could use a mutable array or a double-linked list to
  achieve O(1) time complexity for both enqueue and dequeue operations. However, functional
  programming relies on pure data structures that preclude mutation or double-linked data
  representations. On the upside, if we can find a purely functional implementation of `Queue`,
  we can use it in concurrent or distributed settings without worrying about side effects.

  The design of efficient purely functional data structures is a rich research area. One classic
  example is the "banker's queue", which uses two lists to achieve amortized O(1) time complexity
  for both enqueue and dequeue operations. The idea is to maintain two lists: one for the front
  of the queue and one for the back. When we dequeue an element, we take it from the front list.
  When we enqueue an element, we add it to the back list. If the front list is empty when we try
  to dequeue, we reverse the back list and use it as the new front list.
-/

structure BankersQueue (α : Type) where
  front : List α
  back : List α

instance BankersQueue.Queue : Queue BankersQueue where
  empty := { front := [], back := [] }
  isEmpty q := q.front.isEmpty && q.back.isEmpty
  enqueue q x := { q with back := x :: q.back }
  dequeue? q :=
    match q.front with
    | x :: xs => some (x, { q with front := xs })
    | [] =>
      match q.back.reverse with
      | [] => none
      | y :: ys => some (y, { front := ys, back := [] })

partial def bfs_banker [BEq α] [Hashable α] := bfsWithQueue BankersQueue α

/-
  The dequeue operation checks if the front list is empty. If it is, it reverses the back list
  and uses it as the new front list. This way, we ensure that both enqueue and dequeue operations
  are efficient. Specifically, enqueue runs in O(1) amortized time although `reverse` takes O(n).
  This is acceptable because after each `reverse`, we get n dequeue operations in constant time
  before another `reverse` is needed. Thus, the cost of `reverse` amortizes over the subsequent n
  dequeue operations. Therefore, `bfs_banker` provides an efficient breadth-first search implementation.

  The implementation of efficient immutable data structures is an interesting topic of study.
  You can find an excellent introduction to efficient immutable data structures in
  Chris Okasaki's "Purely Functional Data Structures".
-/

/-
  We have seen how type classes enable behavioral abstraction in functional programming.
  By defining interfaces for data structures and algorithms, we can build flexible and reusable
  components that can work with different implementations. This promotes code reuse and
  separation of concerns, as we can focus on the high-level logic of our algorithms without
  worrying about the low-level details of data structure implementations. Moreover, purely
  functional data structures can be used safely in concurrent and distributed settings, as they
  do not rely on mutable state.
-/
