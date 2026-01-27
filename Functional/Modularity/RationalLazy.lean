import Testing.Assert

/-
  We can use the principle of encapsulation to achieve quite interesting effects.
  For example, we can define a data type for rationals where the normalization
  of the nominator and denominator is done lazily, i.e., only when the values
  are required through `num` or `den`. This can improve performance in scenarios
  where many rational numbers are created and combined, but only a few of them
  are actually inspected.

  For an external user of the `Rational` type, the behavior is identical to
  the eager version we defined in `Rational.lean`.
-/

namespace Lazy

/- Invariant: denominator ≠ 0 ∧ coprime num den  -/
structure Rational where
  /- Hide the internal constructor to prevent violations of invariant -/
  private mk' ::
    private numDen : Thunk (Int × Nat)

def Rational.num (r : Rational) : Int := r.numDen.get.1
def Rational.den (r : Rational) : Nat := r.numDen.get.2

instance : BEq Rational where
  beq r1 r2 := r1.num == r2.num && r1.den == r2.den

/- Smart constructor that ensures the denominator is not zero.
   This is the only constructor accessible from outside this module.
 -/
def Rational.mk (n : Int) (d : Int) : Rational :=
  Rational.mk' (Thunk.mk (fun () =>
    if d = 0 then
      (0, 1)  -- Default to 0/1 if denominator is zero
    else
      let gcd := Int.gcd n d
      (n / gcd * d.sign, d.natAbs / gcd)
  ))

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
private def bad : Rational := Rational.mk' (Thunk.pure (1, 0))
#eval bad.toFloat

/- Check RationalLazyClient.lean to confirm that an external module cannot access the private constructor. -/

end Test

end Lazy
