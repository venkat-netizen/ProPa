/- # Efficient Functional Programming -/

import Testing

/-
  We have seen various functional programming techniques to write clear, concise,
  and reusable code. One aspect we have not yet explored in depth is the run-time
  performance of functional programs.
-/

/- ## Analyzing the Asymptotic Complexity of Functional Programs -/

/-
  How can we determine the asymptotic complexity of a functional program?
  For example, consider a function that computes the length of a list:
-/

def List.len (xs : List α) : Nat :=
  match xs with
  | [] => 0
  | _ :: xs => 1 + len xs

/-
  The time complexity of this function is O(n), where n is the length of the list.
  This is because the function makes a single pass over the list, performing
  a constant amount of work for each element. In general, when using structural recursion,
  the number of recursive calls coincides with the size of the input data structure. Thus,
  we obtain an asymptotic bound O(n * k), where k is the cost of work done per element.
  In case of `List.len`, k is a constant: the function performs a pattern match and an addition
  for each element.

  For another example, consider the function that appends two lists:
-/

def List.app (xs ys : List α) : List α :=
  match xs with
  | [] => ys
  | x :: xs' => x :: app xs' ys

/-
  Again, the time complexity is O(n), where n is the length of the first list, which we structurally
  recurse on. For each element of the first list, we perform a pattern match and a cons operation.

  However, not all list functions are as efficient. Consider the following implementation of list reversal:
-/

def List.rev (xs : List α) : List α :=
  match xs with
  | [] => []
  | x :: xs => (rev xs).app [x]


/-
  The time complexity of this function is O(n²). This is because for each element in the list,
  we make a recursive call to `rev`, which takes O(n) time. However, for each element, we also
  append a single element to the end of the result. We just analyzed that `List.app` takes linear
  time in the first argument, which is `rev xs` in our case. The size of `rev xs` is in O(n), because
  it equals the size of the input list `xs`. Therefore, for each element of `xs`, we also require time
  O(n), that is, k = n. Thus, the overall time complexity is O(n * k) = O(n * n) = O(n²).

  This is unsatisfactory for large lists. If we need to reverse a list with 1000 elements, `List.rev`
  already requires about 1,000,000 computational steps. Hence, this implementation does not scale well.

  How would you implement `List.rev` for single-linked lists in Java?

  ```java
  public void reverse() {
      Node prev = null;
      Node current = head;
      Node next = null;

      while (current != null) {
          next = current.next;  // Store next
          current.next = prev;  // Reverse current node's pointer
          prev = current;       // Move pointers one position ahead
          current = next;
      }
      head = prev;  // Reset head to new front of the reversed list
  }
  ```

  This code has linear time complexity: We traverse the list once and do a constant amount of work
  (4 assignments) for each list element. But, this relies on destructive updates of pointers in memory.
  Pure functional programming does not support destructive updates. But is all hope lost?

  Fortunately not! Indeed, the implementations of `List.length`, `List.append`, and `List.reverse` in
  the standard library of Lean are all efficient, that is, they run in linear time. Let's do some
  measurements to compare the performance of our naive implementations with the efficient standard library:
-/

/- ## Benchmarking -/

/-
  Here is a main function that allows us to run benchmarks from the command line. To register
  this main function, we add an executable configuration to `leanfile.lean` with the following
  entry:

  ```
  lean_exe "benchmark-baseline" where
    root := `Functional.Performance
  ```

  We can then run the benchmarks from the command line as follows:

  ```sh
  lake exe benchmark-baseline <name>
  lake exe benchmark-baseline <name> <start> <stop> <step> <iterations>
  ```

  where `<name>` is one of `length`, `append`, or `reverse`. The optional parameters
  `<start>`, `<stop>`, `<step>`, and `<iterations>` allow us to configure the benchmark
  ranges and the number of iterations per input size. If not provided, default values
  are used.

  (Our little benchmarking framework is defined in `Testing/Benchmark.lean`. Feel free
  to check it out!)
-/
def main (args : List String) : IO Unit := do
  let dir := "benchmark-results"
  let params := Params.parse (args.drop 1)
  match args.head? with
  | some "length" => benchmarkAndStore dir "baseline-length" params (List.singleton ∘ List.len) [List.singleton ∘ List.length]
  | some "append" => benchmarkAndStore dir "baseline-append" params (fun x => List.app x x) [fun x => List.append x x]
  | some "reverse" => benchmarkAndStore dir "baseline-reverse" params List.rev [List.reverse]
  | _ => IO.println "Unknown benchmark."

/-
  The benchmarks print the running times of our naive implementation and compares it to the
  one from the standard library. Moreover, the results are stored in CSV files in the
  `benchmark-accumulators` directory for further analysis.

  In the main directory of the course repository, you can find a script HTML file
  `benchmark-plot.html` that can be used to visualize the benchmark results stored.
  Let's see how our naive implementations compare to the efficient standard library ones!

  For `length`, the performance graph seems to confirm that both our naive and the library
  implementations run in linear time. However, our naive implementation appears to have
  a slightly higher constant factor, making it increasingly slower as the list size grows.

  For `append`, we obtain similar results: Both implementations run in linear time, but our naive
  implementation has a higher constant factor.

  However, for `reverse`, the performance difference is dramatic. While the standard library
  implementation runs in linear time, our naive implementation quickly becomes impractical
  for lists larger than a few thousand elements due to its quadratic time complexity.

  If we want to be able to develop software using functional programming, we need to understand
  how to write efficient algorithms that scale well with input size. Let's see how we can
  improve our `List.rev` implementation to achieve linear time complexity while adhering
  to the principles of pure functional programming.
-/
