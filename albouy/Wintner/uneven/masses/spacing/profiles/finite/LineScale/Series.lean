module

public import LineScale.Factor
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace LineScale
noncomputable section
open LineDigits Finset
variable {R : Type} [Field R] [CharZero R]


abbrev Series (R : Type) := ℕ → R

/-- Endpoints are handled separately in the scaled products. -/
def mid {R : Type} [AddCommMonoid R] (i : ℕ) (f : ℕ → R) :=
  ∑ j∈range (i-1), f (j+1)

def cv {R : Type} [CommRing R] (f g : Series R) (i : ℕ) :=
  ∑ j∈range (i+1), f j*g (i-j)

omit [CharZero R] in
lemma cv_split (f g : Series R) {i : ℕ} (h : 0<i) :
    cv f g i = f 0*g i + f i*g 0 + mid i (fun j=>f j*g (i-j)) := by
  unfold cv mid
  rw [sum_range_succ,Nat.sub_self]
  have a : ∑ j∈range i, f j*g (i-j) =
      ∑ j∈range (i-1), f (j+1)*g (i-(j+1)) + f 0*g i := by
    conv_lhs=>rw [←Nat.sub_add_cancel h, sum_range_succ']
    simp [Nat.sub_add_cancel h]
  rw [a]
  ring1

def part (r : ℕ) (d f : Series R) (i j : ℕ) :=
  ((2*((i-j:ℕ):R)+r*(j:R))/(2*i)) * d j * f (i-j)

def invStep (r : ℕ) (d f : Series R) (i : ℕ) :=
  -(∑ j∈range i, part r d f i (j+1))

lemma inv_split (r : ℕ) (d f : Series R) {i : ℕ} (h : 0<i) (e : f 0=1) :
    invStep r d f i = -((r:R)/2*d i + mid i (part r d f i)) := by
  unfold invStep mid
  have a : ∑ j∈range i, part r d f i (j+1) =
      ∑ j∈range (i-1),part r d f i (j+1) + part r d f i i := by
    simpa only [Nat.sub_add_cancel h] using sum_range_succ (fun j=>part r d f i (j+1)) (i-1)
  rw [a,add_comm]
  have b : part r d f i i=(r:R)/2*d i := by
    have ne : (i:R) ≠ 0:=Nat.cast_ne_zero.mpr h.ne'
    rw [part,Nat.sub_self,Nat.cast_zero,e]
    field_simp
    ring1
  rw [b]

def drag (R : Type) [Field R] (i : ℕ) : R := 1-i*((i:R)-1)/2

def kick (a b : Series R) (i : ℕ) := (drag R i*a i + b i)/((i:R)*(i+1))

lemma gain_kick (a b : Series R) {i : ℕ} (h : 0<i) :
    gain R (i+1)*kick a b i = (4*drag R i)*(gain R i*a i) + (4*gain R i)*b i := by
  have ne : (i:R) ≠ 0:=Nat.cast_ne_zero.mpr h.ne'
  have ne' : (i:R)+1 ≠ 0 := by exact_mod_cast (show i+1 ≠ 0 by omega)
  rw [gain_step h,kick]
  field_simp


end

end LineScale
