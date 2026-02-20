import Std

/- # Functional Concurrent Programming -/

/-
  Even though we are using a pure functional programming language,
  we can still write code that runs in parallel and asynchronously.
  This is because Lean's `IO` monad allows us to perform side effects,
  including spawning new threads of execution. At the same time, we
  still benefit from the safety and composability of pure functional programming,
  as the `IO` monad provides a way to structure our code and manage side effects
  in a controlled manner. The lack of mutable state and shared memory in Lean means
  that we can avoid many of the common pitfalls of concurrent programming, such as
  race conditions.
-/


/- ## Asynchronous Programming -/

/-
  Asynchronous programming is a programming paradigm that allows us to write code that
  can perform multiple tasks concurrently without blocking the main thread of execution.
  Let us build an example program that spawns several worker threads and an IO worker
  that asynchronously interacts with the user while the workers are still running. The
  IO worker will periodically check how many active workers are still running and prints
  a message when all workers are done.

  In Lean, we can use the `IO` monad to write asynchronous code, and we can use the
  `IO.asTask` function to spawn new threads of execution. The `async` function defined
  below takes an `IO` action and runs it in a new thread, allowing the main thread to
  continue executing without waiting for the action to complete. This is useful for performing
  long-running tasks or tasks that involve waiting for external resources, such as network
  requests or file I/O.
-/

def async (f : IO α) : IO Unit := do
  -- spawns `f` in a new thread, returns immediately without waiting for `f` to complete
  let _ ← IO.asTask f
  -- `IO.asTask` returns a handle on the spawned task, but we ignore it here
  pure ()

/-
  Let us implement a worker that simulates doing some work by sleeping for a random amount of time
  between 100 and 1000 ms. The worker finishes when it has been active at least `durationMs` milliseconds.
  When the worker finishes, it calls a user-provided callback `finished` to signal that it is done.
-/

partial def slowWorker (id : Nat) (durationMs : Nat) (finished : IO Unit := pure ()) (active : Nat := 0) : IO Unit := do
  IO.println s!"Worker {id} is working... ({active}/{durationMs})"

  -- simulate doing work by sleeping for a random amount of time between 100 and 1000 ms
  let pause ← IO.rand 100 1000
  IO.sleep pause.toUInt32

  if active < durationMs then
    slowWorker id durationMs finished (active + pause)
  else
    IO.println s!"Worker {id} is done!"
    -- call the callback to signal that this worker is finished
    finished

/-
  The IO worker periodically checks how many active workers are still running and prints a message when all workers
  are done. It takes an optional argument `getActiveWorkerCount` which is an `IO` action that returns the number of
  active workers. If not provided, it defaults to returning 1, which means it will never exit on its own.
-/

partial def ioWorker (getActiveWorkerCount : IO Nat := pure 1) : IO Unit := do
  let active ← getActiveWorkerCount
  if (active == 0) then
    IO.println "             All workers are done, IO worker is exiting!"
  else
    IO.println s!"           IO Worker is waiting on {active} active workers..."
    -- wait 500ms before checking again
    IO.sleep 500
    ioWorker getActiveWorkerCount

/-
  The `main` function spawns several worker threads and an IO worker that interacts with the user while the workers are
  still running. In the first version, the workers do not communicate or share any state.
-/

def main_nomutex : IO Unit := do
  for i in [0:10] do
    let duration ← IO.rand 3000 7000
    async $ slowWorker i duration
  async ioWorker
  -- the main thread finishes here, the workers keep running in the background until they are done

/-
  In the second version, we use a `Std.Mutex` to keep track of how many active workers are still running. Each worker
  decrements the count of active workers when it finishes, and the IO worker checks this count to determine when all
  workers are done.

  We use a mutex to protect access to the shared state (the count of active workers) to ensure that updates to this state
  are atomic and thread-safe. Shared state without proper synchronization can lead to race conditions:
  Since `modify (· - 1)` is equivalent to `get >>= fun n => set (n - 1)`, if two workers finish at the same time,
  they might both `get` the same value of active workers and then both write back the same decremented value, resulting in
  an incorrect count. By using a mutex, we ensure that only one worker can modify the count at a time, preventing this issue.

  Except for the mutex, there is no mutable state in our program since we relied on functional programming principles.
  This avoids many of the common pitfalls of concurrent programming, such as race conditions, and allows us to write
  safe and composable concurrent code.
-/

def main_mutex : IO Unit := do
  let workers := 10
  let activeWorkers ← Std.Mutex.new workers
  for i in [0:workers] do
    let duration ← IO.rand 3000 7000
    async $ slowWorker i duration (activeWorkers.atomically (modify (· - 1)))
  async $ ioWorker (activeWorkers.atomically get)
  -- the main thread finishes here, the workers keep running in the background until they are done

def main := main_mutex
