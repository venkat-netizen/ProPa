import Testing.Assert

/-
  We have seen how type classes enable data abstraction and behavioral abstraction,
  which improves the modularity of our code: Our code was more reusable (e.g., BFS)
  and easier to extend (e.g., new buildings, new queue implementations).

  Another important aspect of modularity is encapsulation and information hiding.
  By restricting access to the internal representation of data types, we can ensure
  that their invariants are preserved. This makes it easier to reason about code
  that uses these data types, since we can rely on their invariants without having
  to check them everywhere. Moreover, it allows us to change the internal aspects of
  the data type without affecting code that uses it, as long as the public interface
  remains the same.

  In this section, we will implement a `Rational` data type that represents rational
  numbers (fractions). We will ensure that the denominator is never zero and that the
  fraction is always in reduced form (i.e., the numerator and denominator are coprime).
  This invariant is preserved by hiding the internal constructor.
-/

/- Invariant: denominator ≠ 0 ∧ coprime num den  -/
structure Rational where
  /- Hide the internal constructor to prevent violations of invariant -/
  private mk' ::
    num : Int
    den : Nat
deriving BEq


/- Smart constructor that ensures the denominator is not zero.
   This is the only constructor accessible from outside this module.
 -/
def Rational.mk (n : Int) (d : Int) : Rational :=
  if d = 0 then
    { num := 0, den := 1 }  -- Default to 0/1 if denominator is zero
  else
    let gcd := Int.gcd n d
    Rational.mk' (n / gcd * d.sign) (d.natAbs / gcd)

infixl:72 " /. " => Rational.mk

instance : Repr Rational where
  reprPrec r _ := s!"{r.num} /. {r.den}"

#eval 3 /. 4
#eval 3 /. -4
#assert (3 /. -4) == (-3 /. 4)
#assert (-3 /. -4) == (3 /. 4)

#assert (5 /. 0) == (0 /. 1)  -- Denominator zero case
#assert (-12 /. -96) == (1 /. 8)

instance : Zero Rational where
  zero := Rational.mk 0 1

instance : Add Rational where
  add r1 r2 :=
    Rational.mk
      (r1.num * Int.ofNat r2.den + r2.num * Int.ofNat r1.den)
      (Int.ofNat (r1.den * r2.den))

instance : One Rational where
  one := Rational.mk 1 1

instance : Mul Rational where
  mul r1 r2 :=
    Rational.mk
      (r1.num * r2.num)
      (Int.ofNat (r1.den * r2.den))

#assert (1 /. 2 + 1 /. 3) == (5 /. 6)
#assert (1 /. 4 + 3 /. 4) == (1 /. 1)
#assert (2 /. 3 + (-2) /. 3) == (0 /. 1)

#assert (2 /. 3 * 3 /. 4) == (1 /. 2)
#assert (-2 /. 3 * 3 /. -4) == (1 /. 2)
#assert (2 /. 3 * 0 /. 1) == (0 /. 1)

def Rational.toFloat (r : Rational) : Float := Float.ofInt r.num / Float.ofNat r.den


namespace Test

def r : Rational := 3 /. 4
#assert r.num == 3
#assert r.den == 4

/- We're in the same module, thus we can access the private constructor directly -/
private def bad : Rational := Rational.mk' 1 0
#eval bad.toFloat

/- Check RationalClient.lean to confirm that an external module cannot access the private constructor. -/

end Test
