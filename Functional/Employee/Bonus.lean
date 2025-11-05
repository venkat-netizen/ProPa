
/- # Data Processing in Functional Programming -/

/-
  In this module, we will build upon our employee data model to implement various salary bonus
  calculations. We will explore different functional programming techniques such as
  pattern matching and list processing to compute theses bonuses in a clear and concise manner.
-/

import Testing

/-
  New concept: Modules and Imports

  As our programs grow larger, we want to organize our code into multiple files or modules.
  Every file in Lean is a module. The module name is derived from the file path. For example,
  a file located at `Functional/Employee/Data.lean` defines a module named `Functional.Employee.Data`.
  We can import this module in another file using the `import` command.

  Note: When you change an imported file, you need to restart the Lean server in your editor
  to make sure the changes are picked up. This is because Lean caches compiled modules for performance.
  You will usually get notified by your editor when a restart is needed.
-/

import Functional.Employee.Data

#eval Examples.alice.salary



-- ==========================
-- Bonus 1: Based on an employee's seniority level
-- ==========================

/-
  The first bonus is based on the employee's seniority level. The rules are as follows:
  - Managers receive a bonus of 5% of their salary.
  - Directors receive a bonus of 15% of their salary.
  - Board members receive a bonus of 40% of their salary.
  - All other employees do not receive a seniority bonus.
  We will implement this using different styles to illustrate various functional programming techniques.
-/

open SeniorityLevel

/-
  Version 1: Nested if-then-else

  This is the most straightforward translation of the rules into code.
  This style is common in imperative programming languages.
-/
def seniorityBonus1 (e : Employee) : Float :=
  if e.seniority == Manager then
    0.05 * e.salary
  else if e.seniority == Director then
    0.15 * e.salary
  else if e.seniority == Board then
    0.40 * e.salary
  else
    0.0

/-
  Version 2: Factor out multiplication

  This version first determines the bonus rate based on seniority, then multiplies by salary.
  This reduces code duplication and improves readability. Here we benefit from Lean being an
  expression-based language, allowing us to bind intermediate results using `let`, even when
  they are computed with a conditional.
-/
def seniorityBonus2 (e : Employee) : Float :=
  let rate :=
    if e.seniority == .Manager then 0.05
    else if e.seniority == .Director then 0.15
    else if e.seniority == .Board then 0.40
    else 0
  rate * e.salary

/-
  New concept: Pattern matching

  Pattern matching is a powerful feature in functional programming that allows us to destructure and analyze data types.
  A pattern match analyzes a single value against multiple patterns and selects exactly one branch.
  Lean provides the following syntax for pattern matching:
    match value with
    | pattern1 => result1
    | pattern2 => result2
    | ...
  Each pattern is checked in order, and the first matching pattern determines the result.

  Pattern matching is particularly useful for inductive types, such as our `SeniorityLevel` type.
  We can use constructor patterns to match specific seniority levels directly, and we can use a wildcard pattern `_` to match any other case.
-/

/-
  Version 3: Pattern matching (functional style)

  This version uses pattern matching to directly associate each seniority level with its bonus rate.
  This is a common functional programming technique that improves clarity and conciseness.
  In particular, pattern matching makes it clear that we are dispatching based on the value of `e.seniority`.
  In contrast, the previous versions used conditional expressions that permit arbitrary boolean conditions,
  which can make it harder to see the structure of the code.
-/
def seniorityBonus3 (e : Employee) : Float :=
  let rate := match e.seniority with
    | Manager => 0.05
    | Director => 0.15
    | Board => 0.40
    | _ => 0
  rate * e.salary

#assert (seniorityBonus3 Examples.alice) == 0.0
#assert (seniorityBonus3 Examples.bob) == 0.0
#assert (seniorityBonus3 Examples.carol) == 0.0
#assert (seniorityBonus3 Examples.david) == 52000.0
#assert (seniorityBonus3 Examples.eve) == 4250.0



/-
  Bonus 2: Departments redistribute part of the company's profits based on the following formula:

  - 10% of the company's total profit is allocated for department bonuses.
    This amount is divided equally among all departments.
  - If a department was profitable during the year, it receives its share of the bonus pool.
    Each department redistributes a fixed percentage of its share to its employees:
    - Engineering redistributes 10% of their profits to employees
    - Sales redistributes 8% of their profits to employees
    - Marketing redistributes 3% of their profits to employees
-/


def bonusDistribution (dept : Department) : Float :=
  match dept with
  | Department.Engineering _ => 0.10
  | Department.Sales _ => 0.08
  | Department.Marketing => 0.03

/-- Calculate the share of the total bonus allocated to each department. -/
def departmentBonusShare (report : YearlyReport) : Float :=
  let companyProfit := report.totalProfit
  let allDepsBonus := companyProfit * 0.1  -- 10% of profit for bonuses
  let numDepartments := report.company.departments.length.toFloat
  allDepsBonus / numDepartments


/-
  New concept: List functions

  Lean provides a variety of functions for working with lists, including `find?`, `filter`, and `map`.
  These functions allow us to process lists in a functional style, without explicit loops or recursion.
  - `find?` takes a predicate function and returns the first element that satisfies the predicate, wrapped in `some`.
    If no element satisfies the predicate, it returns `none`.
  - `filter` takes a predicate function and returns a new list containing only the elements that satisfy the predicate.
  - `map` takes a function and applies it to each element of the list, returning a new list of the results.
  We will see more list functions and define our own later in the course.
-/

#eval Examples.company.employees.find? (fun e => e.name == "Alice")
#eval Examples.company.employees.find? (fun e => e.id == 2)
#eval Examples.company.employees.find? (fun e => e.salary > 80000)

#eval Examples.company.employees.filter (fun e => e.salary > 80000)
#eval Examples.report.deptPerformance.filter (fun p => p.profitable)

#eval Examples.company.employees.map (fun e => e.name)
#eval Examples.company.employees.map (fun e => e.salary * 1.1)  -- 10% raise for all employees


/-- Find all employees in the company that belong to department `d`. -/
def departmentEmployees (d : Department) (company : Company) : List Employee :=
  company.employees.filter (fun e => e.dept == d)

/-- Check if a department was profitable based on the yearly report.

  Yields `true` if the department is found in the report with `profitable = true`.
  Technically, we use `Option.isSome` to convert the `Option` result of `find?` into a `Bool`.
-/
def isDepartmentProfitable (d : Department) (report : YearlyReport) : Bool :=
  report.deptPerformance.find? (fun p => p.dept == d && p.profitable) |> Option.isSome


/-- Calculate the department bonus for an employee based on the yearly report. -/
def departmentBonus (e : Employee) (report : YearlyReport) : Float :=
  let share := departmentBonusShare report
  let bonusPotential := share * bonusDistribution e.dept
  let bonus := if isDepartmentProfitable e.dept report then bonusPotential else 0.0
  let depEmployees := departmentEmployees e.dept report.company
  bonus / depEmployees.length.toFloat  -- Equal split

#eval (departmentBonus Examples.alice Examples.report) -- Engineering Backend, profitable
#eval (departmentBonus Examples.bob Examples.report)   -- Sales Internal, profitable
#eval (departmentBonus Examples.carol Examples.report) -- Engineering Frontend, not profitable
#eval (departmentBonus Examples.david Examples.report) -- Marketing, profitable
#eval (departmentBonus Examples.eve Examples.report)   -- Sales Internal, profitable

-- same department -> same department bonus
#assert (departmentBonus Examples.bob Examples.report) == (departmentBonus Examples.eve Examples.report)



/-
  Bonus 2, version 2: Employees can be member of multiple departments

  The employee gets a share of the department bonus from each department they belong to.
  We must update the calculation of the department bonus accordingly.
  We introduce a new structure `DepartmentAssignment` that maps employees to their departments.
-/

structure DepartmentAssignment where
  of : Employee → List Department

/-
  We define a local function `bonus` inside `departmentBonus2` to compute the bonus for a single department.
  We then map this function over all departments the employee belongs to and sum the results.
-/
def departmentBonus2 (e : Employee) (report : YearlyReport) (assignment : DepartmentAssignment) : Float :=
  let share := departmentBonusShare report
  let bonus (d : Department) : Float :=
    let bonusPotential := share * bonusDistribution d
    let bonus := if isDepartmentProfitable d report then bonusPotential else 0.0
    let depEmployees := departmentEmployees d report.company
    bonus / depEmployees.length.toFloat  -- Equal split
  let bonuses := assignment.of e |>.map bonus -- compute the employee's share for each department
  bonuses.sum -- sum bonuses
