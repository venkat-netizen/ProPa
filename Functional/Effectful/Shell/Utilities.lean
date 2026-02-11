

def String.padRight (s : String) (n : Nat) (padChar : Char := ' ') : String :=
  if s.length > n then
    (s.take (n - 3)).toString ++ "..."
  else
    s ++ String.ofList (List.replicate (n - s.length) padChar)

def Nat.pad2 (n : Nat) : String :=
  let s := toString n
  if s.length = 1 then "0" ++ s else s

/- Approximate conversion from FS.SystemTime to YYYY-MM-DD string -/
def IO.FS.SystemTime.fileDate (ts : IO.FS.SystemTime) : String :=
  let seconds := ts.sec.toNat
  let days := seconds / 86400
  let year := 1970 + days / 365  -- rough approximation
  let month := 1 + (days % 365) / 30
  let day := 1 + (days % 365) % 30
  s!"{year}-{month.pad2}-{day.pad2}"
