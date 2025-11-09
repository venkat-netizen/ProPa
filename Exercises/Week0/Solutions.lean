/-
# Week 0
The primary goal of this week's lab is to become familiar with basic commands, defining and calling
functions, list operations, conditional expressions, unit testing, and the use of let bindings.
-/

import Testing


/-
### Exercise 1
Use the `#eval` command to evaluate at least five expressions, such as
- boolean,
- arithmetic,
- list,
- string,
- or if-then-else expressions.
-/

#eval true
/- Do not use the Uppercase True -/
#eval 1
#eval true
#eval let x := true || true; Bool.and (false && false) x
#eval let x := true || true; (false && false).and x
#eval false.and true -- false && true
#eval false && true
#eval "hello Lean 4"
#eval String.append "ABC" " DEF"
#eval let f x := x + 1; f 2
#eval let f x := if x == 1 then 2 else 3; f 2
#eval let f x := if x == 1 then 2 else 3; f 1
#eval [1, 2, 3] |> List.map (fun (x : Int) => x + 1)

-- #eval [1, 2, 3].map (fun x => x + 1)
#eval [1, 2, 3]
  |> List.map (fun x => x + 1)
  |> List.filter (fun x => x > 2)
  |> List.sum
#eval ["123", "456"] |>
  List.map (fun (x : String) => String.append x "1")

#check 1
#check true
def f (x : Nat) : Nat := x
#check f

#check (fun x => x + 1)
#check let f x := if x == 1 then 2 else 3; f

-- let x := 1; let y := 2; x + y
-- (let y := 2; x + y)[x ↦ 1]
-- (let y := 2; 1 + y)
-- (1+y)[y ↦ 2]
-- (1+2)
-- 3


/-
### Exercise 2
Define a function `addThree` that takes three integers (`a`, `b`, and `c`) and returns their sum.
Write several unit tests using `#assert` to verify that your implementation is correct.

(For all subsequent exercises, you are still expected to test your functions, but the requirement
will not be written out.)
-/
def addThree (x y z : Int) : Int := x + y + z
#eval addThree 1 2 3

#assert 1 == 1
#assert (addThree 1 2 3) == 6
#assert (addThree 1 2 3) == (addThree 2 1 3)
#assert (addThree 0 0 1) == 1


/-
### Exercise 3
Define a function `makeFullName` that takes two strings, `firstName` and `lastName`, and returns
a single string that combines them with a space in the middle.
-/

def makeFullName (firstName secondName : String) : String :=
  firstName ++ " " ++ secondName

#check makeFullName

#eval makeFullName "Henry" "Tom"
#assert (makeFullName "ABC" "DEF") == "ABC DEF"


/-
### Exercise 4
Define a function `findMax` that takes two integers, `x` and `y`, and returns the larger one.
-/

def findMax (x y : Int) : Int :=
  if x > y then x else y

#eval findMax 1 2
#eval findMax 100 1
#assert (findMax 1 2) == 2
#assert (findMax 100 1) == 100


/-
### Exercise 5
Define a function `canVote` that takes a natural number `age` and a boolean `isCitizen`. It should
return `true` if and only if the `age` is 18 or greater and `isCitizen` is true.
-/

def canVote (age : Nat) (isCitizen : Bool) : Bool :=
  (age >= 18 && isCitizen)

#assert (canVote 1 true) == false
#assert (canVote 19 false) == false
#assert (canVote 30 true) == true

/-
### Exercise 6
Define a function `diffOfSquares` that takes two integers, `x` and `y`.
It should calculate `(x + y) * (x - y)`.
Use let bindings to store the `x + y` part and the `x - y` part in separate variables before
multiplying them.
-/
def diffOfSquaresBasic (x y : Int) : Int :=
  (x + y) * (x - y)

def diffOfSquares (x y : Int) : Int :=
  let a := x + y
  let b := x - y
  a * b

#assert (diffOfSquares 1 2) /- (1 + 2) * (1 - 2) -/ == -3
#assert (diffOfSquares 2 2) /- (2 + 2) * (2 - 2) -/ == 0
/- (x + y) (x - y) = x ^ 2 - y ^ 2 -/



/-
### Exercise 7
Define a function `getQuadrant` that takes two integers, `x` and `y`, representing a 2D coordinate.
The function should return a string describing which quadrant the point `(x, y)` lies in:
- `"Upper right"`: `x` is positive and `y` is positive.
- `"Upper left"`: `x` is negative and `y` is positive.
- `"Lower left"`: `x` is negative and `y` is negative.
- `"Lower right"`: `x` is positive and `y` is negative.
- You should also handle the cases where `x` or `y` (or both) are zero:
  - If `x` is zero and `y` is not, return `"On Y-axis"`.
  - If `y` is zero and `x` is not, return `"On X-axis"`.
  - If both `x` and `y` are zero, return `"Origin"`.
-/

def getQuadrant (x y : Int) : String :=
  if x > 0 && y > 0 then
    "Upper right"
  else if x < 0 && y > 0 then
    "Upper left"
  else if x < 0 && y < 0 then
    "Lower left"
  else if x > 0 && y < 0 then
    "Lower right"
  else if x == 0 && y == 0 then
    "Origin"
  else if x == 0 && y != 0 then
    "On X-axis"
  else
    "On Y-axis"


#assert (getQuadrant 1 1) == "Upper right"
#assert (getQuadrant (-1) 1) == "Upper left"
#assert (getQuadrant (-1) (-1)) == "Lower left"
#assert (getQuadrant 1 (-1)) == "Lower right"
#assert (getQuadrant 0 0) == "Origin"
#assert (getQuadrant 0 1) == "On X-axis"
#assert (getQuadrant 1 0) == "On Y-axis"



/-
### Exercise 8
Find out how many numbers in a list are both even and greater than 10.
-/

def evenGreaterThanTen (l : List Int) : Int :=
  l |> List.filter (fun x => x % 2 == 0)
    |> List.filter (fun x => x > 10)
    |> List.length

#assert (evenGreaterThanTen []) == 0
#assert (evenGreaterThanTen [1, 2, 3, 4, 5]) == 0
#assert (evenGreaterThanTen [1, 2, 3, 4, 12]) == 1
#assert (evenGreaterThanTen [99, 19]) == 0
#assert (evenGreaterThanTen [99, 19, 100]) == 1



def evenGreaterThanTen₁ (l : List Int) : Int :=
  l |> List.filter (fun x => x % 2 == 0 && x > 0)
    |> List.length

def evenGreaterThanTen₂ (l : List Int) : Int :=
  l |> List.filter (fun x => x > 10)
    |> List.filter (fun x => x % 2 == 0)
    |> List.length


/-
### Exercise 9
Calculate a single number by summing the squares of only the odd numbers.
-/

def sumOfSqaureOfOdd (l : List Int) : Int :=
  l |> List.filter (fun x => x % 2 == 1)
    |> List.map (fun x => x * x)
    |> List.sum

#assert (sumOfSqaureOfOdd []) == 0
#assert (sumOfSqaureOfOdd [1, 2, 3, 4, 5]) == 35
#assert (sumOfSqaureOfOdd [1, 3, 5]) == 35
#assert (sumOfSqaureOfOdd [2, 4, 6]) == 0
