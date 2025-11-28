
/- ## Tail Calls -/

import Testing

/-
  We have seen that our recursive functions sometimes have suboptimal time complexity
  compared to the implementations from the standard library. Let's have a look at definition
  of `List.length` in Lean's standard library and compare it to ours.
-/

/- Our implementation of List.length -/
def List.len (xs : List α) : Nat :=
  match xs with
  | [] => 0
  | _ :: xs => 1 + len xs

/- Navigate to Lean's length implementation! -/
#check List.length

/-
  The standard library implementation of `List.length` is very similar to ours. It uses
  slightly different syntax, but performs the same computational steps. So how can it be
  faster?

  Well, there is a comment on `List.length` that gives it away:

  > This function is overridden in the compiler to `lengthTR`, which uses constant stack space.

  Indeed, the compiler replaces calls to `List.length` with calls to `List.lengthTR`, which
  computes the same result. Let's look at its definition:
-/

#check List.lengthTR

/-
  `List.lengthTR` uses a helper function `List.lengthTRAux` with the following signature:
  `def List.lengthTRAux : List α → Nat → Nat`. This function not only takes the list whose
  length we want to compute, but also an additional `Nat` parameter. This parameter is called
  an accumulator. It accumulates the length of the list that we have already processed. As we
  process further `cons` cells, we increment the accumulator to reflect the increased length of the
  seen prefix. Here's a reimplementation of `List.lengthTR` and its helper function:
-/

def List.lenTRAux (xs : List α) (acc : Nat) : Nat :=
  match xs with
  | [] => acc
  | _ :: xs => xs.lenTRAux (acc + 1)

def List.lenTR (xs : List α) : Nat := xs.lenTRAux 0

/-
  Let's analyze the time complexity of `List.lenTR`. The function `List.lenTRAux` traverses
  the input list `xs` exactly once. For each element in the list, it performs a pattern match
  and an addition operation to increment the accumulator. Both of these operations take constant
  time. Therefore, if the length of the input list is n, the overall time complexity of
  `List.lenTR` is O(n), which is the same as our original implementation.

  However, the key difference is that `List.lenTR` is tail-recursive. This means that the
  recursive call to `lenTRAux` is the last operation performed in the function. When a tail
  call occurs, this provides unique optimization opportunities for the compiler, known as
  tail-call optimization::

  1. For a tail call, there is no need to keep track of where the call came from, since there are
     no further operations to perform after the call. That means, we do not need to keep the current
     function's stack frame around. Thus, tail calls do not grow the call stack, saving memory and
     allowing arbitrarily deep recursion without stack overflow.
  2. When a function makes a tail call to itself, the compiler can reuse the caller's stack frame
     for the callee. This optimization eliminates the overhead of creating a new stack frame for
     tail calls entirely, which saves execution time.
  3. When all recursive calls of a function are tail calls, we call the function tail-recursive.
     In this case, we can optimize the entire function into a simple loop. This transformation
     removes the overhead of function calls altogether, leading to significant performance improvements.

  In summary, while both `List.len` and `List.lenTR` have the same time complexity of O(n),
  `List.lenTR` benefits from tail-call optimization, which improves its performance and
  stack usage.
-/

/- ## Accumulators -/

/-
  We have already seen an example of using an accumulator in `List.lenTR`. The accumulator
  parameter `acc` keeps track of the length of the list that has already been processed.
  By incrementing this accumulator as we traverse the list, we can compute the total length
  without needing to perform additional operations after the recursive calls. This made our
  function tail-recursive and allowed for optimizations that improved performance.

  We would like to improve `List.rev` using an accumulator, similar to how we improved `List.len`.
  But how can we come up with the right accumulator and the right helper function? We can narrow
  down the search space by understanding the general structure of accumulator-based functions.
  At any given time, an accumulator-based function has seen a prefix of the input data and has
  built up some intermediate result in the accumulator. It then processes the remaining input data,
  updating the accumulator as it goes. Therefore, an accumulator-based function must satisfy the
  following identity:

  ```lean
  fTRAux xs acc = acc ⊕ f xs
  ```

  Here, `fTRAux` is the accumulator-based version of the function `f`. The result of `fTR` must be
  identical to somehow combining the intermediate result `acc` with the result of the remaining
  input `f xs`. We use the symbol `⊕` to denote a binary operator that combines these two pieces
  of information. We can then define `fTR` as `fTR xs = fTRAux xs init`, where `init` is the
  initial value of the accumulator. Moreover, we require `fTR xs = f xs`, so that we can use the
  tail-recursive version as a drop-in replacement for the original function. From these equations,
  we immediately derive `f xs = fTR xs = fTRAux xs init = init ⊕ f xs`. This means that `init`
  must be chosen such that `init ⊕ f xs = f xs`. In other words, `init` must be the left-neutral
  element of the operator `⊕`.
-/


/-
  We have narrowed down the search space for suitable accumulators, but we still need to find
  the right operator `⊕` and the right `init` value. Unfortunately, this requires some creativity
  and insight into the problem at hand, as there is no general recipe. Let's go back to List.length:

  ```lean
  def List.len (xs : List α) : Nat :=
    match xs with
    | [] => 0
    | _ :: xs => 1 + len xs
  ```

  We want to keep track of the length of the seen prefix. Initially, we have not seen any elements,
  hence `init = 0` makes sense. To combine the length of the seen prefix with the length of the
  remaining list, we can use addition, hence `⊕ = +`. Indeed, addition has `0` as its left-neutral,
  so this choice is consistent with our earlier observation.

  Now, we can define the accumulator-based helper function `List.lenTRAux` such that it satisfies
  the identity `lenTRAux xs acc = acc + len xs`. We do so by case analysis on `xs`:

  - Base case `xs = []`:
    ```
      lenTRAux [] acc
      = acc + len []                        -- by our identity
      = acc + 0                             -- by definition of len
      = acc                                 -- since 0 is neutral for +
    ```
  - Recursive case `xs = x :: xs'`:
    ```
      lenTRAux (x :: xs') acc
      = acc + len (x :: xs')                  -- by our identity
      = acc + (1 + len xs')                   -- by definition of len
      = (acc + 1) + len xs'                   -- by associativity of +
      = lenTRAux xs' (acc + 1)                 -- by our identity again!
    ```

  Putting it all together, we obtain exactly the definitions from above:

  ```lean
  def List.lenTRAux (xs : List α) (acc : Nat) : Nat :=
    match xs with
    | [] => acc
    | _ :: xs => xs.lenTRAux (acc + 1)

  def List.lenTR (xs : List α) : Nat := xs.lenTRAux 0
  ```
-/

/- ## Accumulator-based List Reversal -/

/-
  Let's now apply the same technique to `List.rev`. Recall its definition:
-/

def List.rev (xs : List α) : List α :=
  match xs with
  | [] => []
  | x :: xs => (rev xs) ++ [x]

/-
  First, we need to choose a suitable accumulator. When reversing a list, we want to build up
  the reversed list incrementally. A natural choice for the accumulator is another list that
  holds the elements that have already been reversed. Initially, we have not seen any elements,
  so the initial value of the accumulator should be the empty list: `init = []`. Next, we need to choose
  a suitable operator `⊕` to combine the reversed prefix `acc` with the reversed suffix `rev xs`
  in our identity: `revTRAux xs acc = acc ⊕ rev xs`. Since `rev (ps ++ xs) = (rev ys) ++ (rev ps)`,
  we should choose `⊕ = flip List.append`. Function `flip` just switches the order of the arguments,
  that is, `flip List.append xs ys = ys ++ xs`. This choice is consistent with our earlier observation
  about the initial value, since `flip List.append [] xs = xs` for any list `xs.

  Now, we can define the accumulator-based helper function `List.revTRAux` such that it satisfies
  the identity `revTRAux xs acc = flip List.append acc (rev xs)`. We do so by case analysis on `xs`:

  - Base case `xs = []`:
    ```
      revTRAux [] acc
      = flip List.append acc (rev [])          -- by our identity
      = rev [] ++ acc                          -- by definition of flip
      = [] ++ acc                              -- by definition of rev
      = acc                                    -- since [] is neutral for flip List.append
    ```
  - Recursive case `xs = x :: xs'`:
    ```
      revTRAux (x :: xs') acc
      = flip List.append acc (rev (x :: xs'))        -- by our identity
      = rev (x :: xs') ++ acc                        -- by definition of flip
      = (rev xs' ++ [x]) ++ acc                      -- by definition of rev
      = rev xs' ++ ([x] ++ acc)                      -- by associativity of ++
      = rev xs' ++ (x :: acc)                        -- by definition of ++
      = flip List.append (x :: acc) (rev xs')        -- by definition of flip
      = revTRAux xs' (x :: acc)                      -- by our identity
    ```

  Putting it all together, we obtain the following definitions:
-/

def revTRAux (xs : List α) (acc : List α): List α :=
  match xs with
  | [] => acc
  | x :: xs => revTRAux xs (x :: acc)

def List.revTR (xs : List α) : List α := revTRAux xs []

/-
  Let's consider an example execution trace for `List.revTR` on the input list `[1, 2, 3, 4, 5]`:

  ```lean
    revTRAux (1 :: 2 :: 3 :: 4 :: 5 :: nil) nil
    = revTRAux (2 :: 3 :: 4 :: 5 :: nil)    (1 :: nil)
    = revTRAux (3 :: 4 :: 5 :: nil)         (2 :: 1 :: nil)
    = revTRAux (4 :: 5 :: nil)              (3 :: 2 :: 1 :: nil)
    = revTRAux (5 :: nil)                   (4 :: 3 :: 2 :: 1 :: nil)
    = revTRAux nil                          (5 :: 4 :: 3 :: 2 :: 1 :: nil)
  ```

  Each recursive step only performs exactly one cons operation (O(1)). Therefore, `List.revTR` runs
  in linear time O(n), where n is the length of the input list. We have used an accumulator to transform
  the original quadratic-time `List.rev` into a linear-time `List.revTR`, while still adhering to
  the principles of pure functional programming.
-/

/- ## Accumulator-based List Append -/

/-
  Let's apply the accumulator technique to `List.append`. Recall its definition:
-/

def List.app (xs ys : List α) : List α :=
  match xs with
  | [] => ys
  | x :: xs => x :: app xs ys

/-
  We want to define an accumulator-based version `List.appTR` of `List.app`. The function
  `List.app` takes two lists `xs` and `ys` and appends them. To use an accumulator, we can
  keep track of the elements of `xs` that we have already processed in the accumulator. Initially,
  we have not seen any elements, so the initial value of the accumulator should be the empty list:
  `init = []`. Next, we need to choose a suitable operator `⊕` to combine the processed prefix
  `acc` with the remaining suffix `ys` in our identity: `appTRAux xs acc ys = acc ⊕ ys`. Since
  appending a list to another list is just concatenation, we can choose `⊕ = List.append`.

  Now, we can define the accumulator-based helper function `List.appTRAux` such that it satisfies
  the identity `appTRAux xs acc ys = acc ++ ys`. We do so by case analysis on `xs`:

  - Base case `xs = []`:
    ```
      appTRAux [] ys acc
      = acc ++ ys                          -- by our identity
    ```
  - Recursive case `xs = x :: xs'`:
    ```
      appTRAux (x :: xs') ys acc
      = acc ++ (x :: xs' ++ ys)                -- by our identity
      = (acc ++ [x]) ++ (xs' ++ ys)            -- by definition of ++
      = appTRAux xs' ys (acc ++ [x])           -- by our identity again
    ```

  Unfortunately, this analysis did not help us much. In the base case, we still need to perform
  the append operation `acc ++ ys`, and in the recursive case, we still need to perform the append
  operation `acc ++ [x]` to update the accumulator. Thus, we have not made any progress towards a
  tail-recursive implementation of `List.app`. We must try a different approach.

  Let's consider the base case again. Since we want to append `ys`, we need to append it to the
  accumulator eventually, because the accumulator only holds the processed elements of `xs`.
  The problem is that functional lists are inherently single-linked, so we can only efficiently add elements
  to the front of a list. The result of the list has the shape `x1 :: x2 :: ... :: xn :: ys`. Therefore,
  we would really like to process the elements of `xs` in reverse order and use the accumulator to
  hold the suffix of the list `xi :: ... :: xn :: ys` that we have built so far. Based on this insight,
  let us change the identity we want to satisfy to the following:

  ```lean
  appTRAux xs acc ys = rev xs ++ acc
  ```

  Let's try to derive an efficient tail-recursive implementation based on this new identity.

  - Base case `xs = []`:
    ```
      appTRAux [] ys acc
      = rev [] ++ acc                        -- by our identity
      = [] ++ acc                            -- by definition of rev
      = acc                                  -- since [] is neutral for ++
    ```
  - Recursive case `xs = x :: xs'`:
    ```
      appTRAux (x :: xs') ys acc
      = rev (x :: xs') ++ acc                  -- by our identity
      = (rev xs' ++ [x]) ++ acc                -- by definition of rev
      = rev xs' ++ ([x] ++ acc)                -- by associativity of ++
      = rev xs' ++ (x :: acc)                  -- by definition of ++
      = appTRAux xs' ys (x :: acc)             -- by our identity
    ```

  This worked out much better. In the base case, we simply return the accumulator, and in the recursive
  case, we only need to perform a cons operation to update the accumulator. Also note that we are not
  actually using the second argument `ys` of `appTRAux` at all, since we expect `init = ys`. Putting
  it all together, we obtain the following definitions:
-/

def appTRAux (xs acc : List α) : List α :=
  match xs with
  | [] => acc
  | x :: xs => appTRAux xs (x :: acc)

def List.appTR (xs ys : List α) : List α := appTRAux xs.reverse ys


/- ## Benchmarking Accumulator-based Implementations -/

/-
  Let us repeat our benchmarking from before, this time comparing our accumulator-based versions
  to the implementations from the standard library. Did we manage to match their performance?
-/

def main (args : List String) : IO Unit := do
  let dir := "benchmark-results"
  let params := Params.parse (args.drop 1)
  match args.head? with
  | some "length" => benchmarkAndStore dir "accumulator-length" params (List.singleton ∘ List.lenTR) [List.singleton ∘ List.length]
  | some "append" => benchmarkAndStore dir "accumulator-append" params (fun x => List.appTR x x) [fun x => List.append x x]
  | some "reverse" => benchmarkAndStore dir "accumulator-reverse" params List.revTR [List.reverse]
  | _ => IO.println "Unknown benchmark."
