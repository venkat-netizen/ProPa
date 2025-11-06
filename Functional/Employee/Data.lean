/- # Data modeling in Functional Programming -/

/-
  We start our journey into functional programming by modeling a company's employee data.
  This includes employees, their departments, salaries, and yearly reports. We will later
  build on this data model to compute various statistics about the company.

  Data modeling is a crucial skill in functional programming, as it allows us to represent complex
  real-world entities in a structured way. Whereas in object-oriented languages
  we would use classes and inheritance, in functional programming we use algebraic data types, which include
  structures and inductive types (similar to enums).
-/


/-
  New concept: (non-recursive) inductive data types

  Inductive data types allow us to define types that can take on a finite set of distinct values.
  They are similar to enums in other programming languages. In the following definition, we define
  an inductive type `EngineeringUnit` with three possible values: `Backend`, `Frontend`, and `DevOps`.
  The values of an inductive type are called "constructors".
-/

/- The different kinds of engineering units a company can have -/
inductive EngineeringUnit where
| Backend
| Frontend
| DevOps
deriving Repr, BEq

/-
  New concept: #check

  The `#check` command in Lean allows us to inspect the type of an expression.
  For example, we can check the type of the `EngineeringUnit` constructors we just defined.
-/

/-
  New concept: qualified names

  In Lean, constructors of inductive types are accessed using qualified names.
  This means that we prefix the constructor name with the type name, separated by a dot.
  This helps avoid naming conflicts and makes it clear which type a constructor belongs to.
-/

#check EngineeringUnit.Backend  -- EngineeringUnit
#check EngineeringUnit.Frontend -- EngineeringUnit
#check EngineeringUnit.DevOps   -- EngineeringUnit

#check 1 + 2
#check "Hello, Lean!"
#check [true, false, true]
#check 3.14 * 2



/- The different kinds of sales units a company can have -/
inductive SalesUnit where
| Internal
| External
deriving Repr, BEq


/- A department belongs to one of three areas: engineering, sales, or marketing --/
inductive Department where
| Engineering (unit : EngineeringUnit)
| Sales (unit : SalesUnit)
| Marketing
deriving Repr, BEq

/- The different levels of seniority an employee can have -/
inductive SeniorityLevel where
| Junior
| Senior
| Lead
| Manager
| Director
| Board
deriving Repr, BEq


/-
  New concept: deriving Repr, BEq

  The `deriving Repr, BEq` clause automatically generates implementations
  for the `Repr` and `BEq` interfaces for our inductive types.
  - `Repr` allows us to print values of the type for debugging purposes.
  - `BEq` allows us to compare values of the type for equality.
-/

/- The following evaluation yields a value of type `List Department`, which
   is printed using the `Repr` interface, which is similar to `toString` in Java. -/
#eval [Department.Engineering (EngineeringUnit.Backend), Department.Marketing]

/- The `BEq` implementation allows us to compare values for equality. This is similar
   to `equals` in Java. -/
#eval Department.Engineering EngineeringUnit.Backend == Department.Engineering EngineeringUnit.Backend
#eval Department.Engineering EngineeringUnit.Backend == Department.Marketing



/-
  New concept: structures

  Structures in Lean allow us to group related data together into a single type.
  They are similar to records or structs in other programming languages. Each field
  in a structure has a name and a type. Unlike classes in object-oriented languages
  like Java, a structure does not define methods.
  We will see how to construct structure instances and read fields shortly.
-/

structure Employee where
  id : Nat
  name : String
  salary : Float  -- Annual salary
  dept : Department  -- The employee's primary department
  seniority : SeniorityLevel  -- Contractors may not have seniority
  tenure : Nat  -- Years with company
  deriving Repr, BEq

structure Company where
  employees : List Employee
  departments : List Department  -- All departments in the company
  deriving Repr, BEq

structure Sale where
  id : Nat
  employeeId : Nat
  amount : Float
  date : String
  deriving Repr, BEq

structure DepartmentPerformance where
  dept : Department
  profitable : Bool
  deriving Repr, BEq

structure YearlyReport where
  year : Nat
  company : Company
  totalProfit : Float
  deptPerformance : List DepartmentPerformance  -- Which departments were profitable
  sales : List Sale
  deriving Repr, BEq


-- ==========================
-- Example Data
-- ==========================

/-
  New concept: Namespaces

  Namespaces allow us to group related definitions together and avoid name clashes.
  Here, we define `namespace Examples` to contain our example data for employees and the company.
  Once we `end Examples`, the definitions inside the namespace are only accessible via the qualified
  name such as `Examples.departments`.

  To avoid repeating the type name when accessing constructors inside the namespace,
  we can use the `open` command. This command brings all nested definitions into scope,
  so that we can refer to them without qualification. This is much like an `import Foo.*`
  in other programming languages, avoiding qualified names `Foo.Bar`.
-/

namespace Examples

/- We can write `Backend` instead of `EngineeringUnit.Backend` until
   we close the current namespace. -/
open Department EngineeringUnit SalesUnit SeniorityLevel

/- Define the company's departments -/
def departments : List Department := [
  Engineering Backend,
  Marketing,
  Engineering Frontend,
  Sales Internal,
  Sales External
]

/- Every structure has an implicit constructor `mk` that we can use create instances. -/

/- alice: 1 Alice, $80,000, Engineering Backend, Senior, 5 years tenure -/
def alice := Employee.mk
  1
  "Alice"
  80000
  (Engineering Backend)
  Senior
  5

/- Alternative syntax using ⟨...⟩ (typed '\<' and '\>') when the target structure is clear from the context.
   Note that we have to annotate the type of `bob` here to avoid ambiguity. -/

/- bob: 2 Bob, $60,000, Sales Internal, Junior, 2 years tenure -/
def bob : Employee := ⟨ 2, "Bob", 60000, (Sales Internal), Junior, 2 ⟩

/- But for complex structures, it's often clearer to use record syntax {x := v,...}.
   This allows us to specify the fields in any order and documents what each field means. -/

/- carol: 3 Carol, $90,000, Engineering Frontend, Lead, 7 years tenure -/
def carol : Employee := {
  id := 3
  name := "Carol"
  salary := 90000
  dept := Engineering Frontend
  seniority := Lead
  tenure := 7
}
/- david: 4 David, $130,000, Marketing, Director, 3 years tenure -/
def david : Employee := {
  id := 4
  name := "David"
  tenure := 3
  seniority := Board
  dept := Marketing
  salary := 130000
}
/- eve: 5 Eve, $85,000, Sales Internal, Manager, 6 years tenure -/
def eve : Employee := {
  id := 5
  name := "Eve"
  salary := 85000
  dept := Sales Internal
  seniority := Manager
  tenure := 6
}

/-
  New concept: field access

  The fields of a structure can be accessed using dot notation `alice.name`.
  Alternatively, we can access fields using the qualified field name as a function `Employee.name bob`.
-/

#eval alice.name
#eval Employee.name bob

/- The employees of our example company. -/
def employees : List Employee := [alice, bob, carol, david, eve]

/- The example company. -/
def company : Company := ⟨employees, departments⟩

/- The performance of each department. -/
def performances : List DepartmentPerformance := [
    ⟨departments[0], true⟩,
    ⟨departments[1], true⟩,
    ⟨departments[2], false⟩,
    ⟨departments[3], true⟩,
    ⟨departments[4], false⟩
  ]

/- The sales made by employees. -/
def sales : List Sale := [
  ⟨1, bob.id, 50000, "2024-01-15"⟩,  -- Bob's sale
  ⟨2, eve.id, 75000, "2024-02-20"⟩,  -- Eve's sale
  ⟨3, bob.id, 30000, "2024-03-10"⟩,  -- Bob's second sale
  ⟨4, eve.id, 45000, "2024-04-05"⟩,  -- Eve's second sale
  ⟨5, carol.id, 20000, "2024-05-12"⟩,-- Carol's sale
  ⟨6, alice.id, 15000, "2024-06-18"⟩, -- Alice's sale
  ⟨7, eve.id, 60000, "2024-07-22"⟩   -- Eve's third sale
]

/- The yearly report for 2024. -/
def report : YearlyReport := ⟨2024, company, 1000000, performances, sales⟩

end Examples
