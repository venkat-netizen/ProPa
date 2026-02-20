/- ## Parallel programming -/

/-
  We can also uses tasks to speed up CPU-bound computations by running them in parallel on multiple cores.
  Let us implement a program that finds all prime numbers in a given list of numbers and then parallelize it.
-/

/-- Tests if `n` is a prime number. -/
partial def isPrime (n : Nat) : Bool :=
  if n < 2 then
    false
  else
    let rec loop (d : Nat) : Bool :=
      if d * d > n then
        true
      else if n % d == 0 then
        false
      else
        loop (d + 1)
    loop 2

/-- Finds all prime numbers in `xs`. -/
def filterPrimesSequential (xs : List Nat) : List Nat :=
  xs.filter isPrime

/-
  The code above is sequential and will run on a single core. To parallelize it,
  we can spawn a new task for each number in the list and check if it is prime in
  parallel. This is an instance of task parallelization: Threads grab tasks from a
  shared queue and execute them in parallel. Task parallelization is a good fit here,
  because the duration of each task (checking if a number is prime) is not known in
  advance and can vary significantly between numbers. For example, `isPrime 1000000000`
  finishes very quickly because it is divisible by 2, while `isPrime 1000000007` takes
  much longer because it is prime.

  Previously, we have used `IO.asTask` to create a concurrent task. However, `IO.asTask`
  can only be run inside the IO monad, which is not ideal for pure functional programming.
  Instead, here we use `Task.spawn` to create a new task and we use `Task.get` to wait for
  the tasks result. With this API, we can write purely functional helper functions for
  parallel programming.

  Function `List.parmap` takes a list of inputs an spawns a new task for each of them. This
  yields a list of tasks. In a second step, we map over the list of tasks and wait for each
  of them to finish, collecting the results.
-/

def List.parmap (xs : List α) (f : α → β) : List β :=
  let tasks := xs.map $ fun x =>
    Task.spawn $ fun () => f x
  tasks.map $ fun t => t.get

/-
  In our example program, we need to filter prime numbers from a list of numbers. We write another
  helper function `List.parfilter` that evaluates the predicate `p` on each element of the list in
  parallel and returns a list of elements that pass the predicate. This is a bit more involved than
  `parmap`, because we need to couple the element `x` with its predicate task. In the second step, we
  retain those `x` where the task evaluates to `true`.
-/

def List.parfilter (xs : List α) (p : α → Bool) : List α :=
  let tasks := xs.map $ fun x =>
    (x, Task.spawn $ fun () => p x)
  tasks.filterMap $ fun (x, t) =>
    if t.get then some x else none

/-
  The Lean compiler has an unfortunate quirk, where it moves pure computations even if they occur inside
  an IO `do` block. For example, the following code will not correctly measure the execution time of
  `num.filter isPrime`, because the code is moved outside of the `do` block.
-/

def main_wrong : IO Unit := do
  let nums := List.range' 1000000000000000000 100 1
  let t0 ← IO.monoNanosNow
  let primes := nums.filter isPrime
  let t1 ← IO.monoNanosNow
  IO.println s!"WRONG Time: {(t1 - t0) / 1_000_000} ms finding {primes.length} primes"

/-
  In some sense, the compiler is a bit too aggressive in its optimizations here. This will be fixed with the
  next compiler release. In the meantime, we can work around this issue by using a helper function `asIO`
  that takes a pure function and wraps it in the `IO` monad, preventing the compiler from moving it outside
  of the `do` block. This allows us to correctly measure the execution time.
-/

def asIO (f : Unit → α) : IO α :=
  pure $ f ()

def main (args : List String) : IO Unit := do
  let start := 1000000000000000000
  let len := args.getD 0 "100" |>.toNat!
  let step := args.getD 1 "1" |>.toNat!

  let nums : List Nat ← pure $ List.range' start len step
  IO.println s!"Generated {nums.length} numbers starting from {start} with step {step}"

  let parStart ← IO.monoNanosNow
  let parPrimes ← asIO $ fun () => nums.parfilter isPrime
  let parStop ← IO.monoNanosNow
  IO.println s!"Parallel time: {(parStop - parStart) / 1_000_000} ms finding {parPrimes.length} primes"

  let seqStart ← IO.monoNanosNow
  let seqPrimes ← asIO $ fun () => nums.filter isPrime
  let seqStop ← IO.monoNanosNow
  IO.println s!"Sequential time: {(seqStop - seqStart) / 1_000_000} ms finding {seqPrimes.length} primes"

  IO.println s!"Speedup: {(seqStop - seqStart) / (parStop - parStart)}x for parallel vs sequential"
