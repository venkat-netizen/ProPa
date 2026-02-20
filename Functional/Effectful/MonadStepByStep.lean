/- ## The Option Monad -/

instance : Monad Option where
  pure x := some x
  bind x f := match x with
    | some v => f v
    | none => none

def safeDiv (a b : Int) : Option Int :=
  if b = 0 then none else some (a / b)

def compute (x y z : Int) : Option Int := do
  let a ← safeDiv x y
  let b ← safeDiv y z
  pure (a + b)

def compute_desugared (x y z : Int) : Option Int :=
  safeDiv x y >>= fun a =>
  safeDiv y z >>= fun b =>
  pure (a + b)

/- Let us inline bind and pure. -/
def compute_inlined (x y z : Int) : Option Int :=
  match safeDiv x y with
  | some v1 => (fun a =>
      match safeDiv y z with
      | some v2 => (fun b =>
          some (a + b))
        v2
      | none => none) v1
  | none => none

/- Now we can normalize this term by beta reduction. -/
def compute_normalized (x y z : Int) : Option Int :=
  match safeDiv x y with
  | some v1 =>
    match safeDiv y z with
    | some v2 => some (v1 + v2)
    | none => none
  | none => none


/- ## The List Monad -/

instance : Monad List where
  pure x := [x]
  bind xs f := xs.flatMap f

/- Using the List Monad -/

def pairs (xs : List α) (ys : List β) : List (α × β) := do
  let a ← xs
  let b ← ys
  return (a, b)

def pairs_desugared (xs : List α) (ys : List β) : List (α × β) :=
  xs >>= fun a =>
  ys >>= fun b =>
  pure (a, b)

def pairs_inlined (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun a =>
    ys.flatMap fun b =>
      [(a, b)]

/-
  This is equivalent to nested foreach loops in other languages.

  ```scala
  for (x <- xs; y <- ys)
    yield (x, y)
  ```
-/

structure Reader (ρ α : Type) where
  run : ρ → α

instance : Monad (Reader ρ) where
  pure x := ⟨fun _ => x⟩
  bind f1 f2 := ⟨fun env =>
    let v := f1.run env
    f2 v |>.run env
  ⟩

def read : Reader ρ ρ :=
  ⟨fun env => env⟩

def withReader {α : Type} (f : ρ → ρ) (comp : Reader ρ α) : Reader ρ α :=
  ⟨fun env => comp.run (f env)⟩

abbrev SessionID := String

def sendRequest (req : String) : Reader SessionID String := do
  let id ← read
  return req ++ id

def sendRequest_desugared (req : String) : Reader SessionID String :=
  read >>= fun id =>
  pure (req ++ id)

def sendRequest_inlined (req : String) : Reader SessionID String :=
  ⟨fun env =>
    let id := (fun env => env) env
    req ++ id
  ⟩

def sendRequest_normalized (req : String) : Reader SessionID String :=
  ⟨fun env =>
    let id := env
    req ++ id
  ⟩

def asAnonymous (f : Reader SessionID α) : Reader SessionID α := do
  withReader (fun _ => "") f

def asAnonymous_inlined (f : Reader SessionID α) : Reader SessionID α :=
  ⟨fun env =>
    f.run ((fun _ => "") env)
  ⟩

def asAnonymous_normalized (f : Reader SessionID α) : Reader SessionID α :=
  ⟨fun _ =>
    f.run ""
  ⟩

def mixedRequests : Reader SessionID String := do
  let r1 ← sendRequest "A"
  asAnonymous (sendRequest r1)

def mixedRequests_desugared : Reader SessionID String :=
  sendRequest "A" >>= fun r1 =>
  asAnonymous (sendRequest r1)

def mixedRequests_inlined : Reader SessionID String :=
  ⟨fun env =>
    let r1 := (sendRequest "A").run env
    (asAnonymous (sendRequest r1)).run env
  ⟩

-- ilnline asAnonymous_normalized and sendRequest_normalized
def mixedRequests_inlined2 : Reader SessionID String :=
  ⟨fun env =>
    let r1 := (fun env =>
      let id := env
      "A" ++ id
    ) env
    (fun _ =>
      (fun env =>
        let id := env
        r1 ++ id
      ) ""
    ) env
  ⟩

def mixedRequests_normalized : Reader SessionID String :=
  ⟨fun env =>
    let r1 := "A" ++ env
    r1 ++ ""
  ⟩
