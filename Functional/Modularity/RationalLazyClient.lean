
import Functional.Modularity.RationalLazy

def r : Lazy.Rational := 3 /. 4
#assert r.num == 3
#assert r.den == 4

/-
  We're in a different module, thus we cannot access the private constructor directly.
  Uncomment the following lines to see the error.
-/
-- def bad : Lazy.Rational := Lazy.Rational.mk' (Thunk.pure (1, 0))
-- #eval bad.toFloat
