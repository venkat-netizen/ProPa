/-
# Week 0
The primary goal of this week's lab is to become familiar with basic commands, defining and calling functions, list operations, pipes, conditional expressions, unit testing, and the use of let bindings.
-/

import Testing


/-
### Execise 1
Use the `#eval` command to evaluate at least five expressions, such as boolean, arithmetic, list, string, or if-then-else expressions.
-/


/-
### Exercise 2
Define a function `addThree` that takes three integers (`a`, `b`, and `c`) and returns their sum.
Write several unit tests using `#assert` to verify that your implementation is correct.

(For all subsequent exercises, you are still expected to test your functions, but the requirement will not be written out.)
-/


/-
### Exercise 3
Define a function `makeFullName` that takes two strings, `firstName` and `lastName`, and returns a single string that combines them with a space in the middle.
-/



/-
### Exercise 4
Define a function `findMax` that takes two integers, `x` and `y`, and returns the one that is larger.
-/

/-
### Exercise 5
Define a function `canVote` that takes a natural number `a`ge and a boolean `isCitizen`. It should return `true` if and only if the `age` is 18 or greater and `isCitizen` is true.
-/

/-
### Exercise 6
Define a function `diffOfSquares` that takes two integers, `x` and `y`. It should calculate `(x + y) × (x - y)`. Use let bindings to store the `(x + y)` part and the `(x - y)` part in separate variables before multiplying them.
-/


/-
### Exercise 7
Define a function `processNumber` that takes an integer `n` which does the following:
	•	Use a let binding to create a variable `doubled` equal to `n` multiplied by 2.
	•	Use an conditional expression to check whether `doubled` is greater than 100.
	•	If `doubled` > 100, return `"Big number!"`.
	•	Otherwise, return `"Small number."`.

-/



/-
### Exercise 8
Define a function `getQuadrant` that takes two integers, `x` and `y`, representing a 2D coordinate. The function should return a string describing which quadrant the point `(x, y)` lies in:
- `"Quadrant 1"`: `x` is positive and `y` is positive.
- `"Quadrant 2"`: `x` is negative and `y` is positive.
- `"Quadrant 3"`: `x` is negative and `y` is negative.
- `"Quadrant 4"`: `x` is positive and `y` is negative.
- You should also handle the cases where `x` or `y` (or both) are zero:
  - If `x` is zero and `y` is not, return `"On Y-axis"`.
  - If `y` is zero and `x` is not, return `"On X-axis"`.
  - If both `x` and `y` are zero, return `"Origin"`.
-/


/-
### Exercise 9
Find out how many numbers in a list are both even and greater than 10.
-/


/-
### Exercise 10
Calculate a single number by summing the squares of only the odd numbers.
-/
