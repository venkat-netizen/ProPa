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


/-
### Exercise 2
Define a function `addThree` that takes three integers (`a`, `b`, and `c`) and returns their sum.
Write several unit tests using `#assert` to verify that your implementation is correct.

(For all subsequent exercises, you are still expected to test your functions, but the requirement
will not be written out.)
-/


/-
### Exercise 3
Define a function `makeFullName` that takes two strings, `firstName` and `lastName`, and returns
a single string that combines them with a space in the middle.
-/


/-
### Exercise 4
Define a function `findMax` that takes two integers, `x` and `y`, and returns the larger one.
-/


/-
### Exercise 5
Define a function `canVote` that takes a natural number `age` and a boolean `isCitizen`. It should
return `true` if and only if the `age` is 18 or greater and `isCitizen` is true.
-/


/-
### Exercise 6
Define a function `diffOfSquares` that takes two integers, `x` and `y`.
It should calculate `(x + y) * (x - y)`.
Use let bindings to store the `x + y` part and the `x - y` part in separate variables before
multiplying them.
-/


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


/-
### Exercise 8
Find out how many numbers in a list are both even and greater than 10.
-/


/-
### Exercise 9
Calculate a single number by summing the squares of only the odd numbers.
-/
