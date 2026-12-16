module

public import ThreeBody.SpatialFareyRadius

/-! # The exact number of binary places needed for each certified interval -/
@[expose] public section
open Set
namespace ThreeBody.Space
namespace Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
variable {D n m k l : ℕ} {q p : ℚ} {G ε y d a b c : ℝ} {M : Masses}


namespace Box
variable {B : Box}


def bits (B : Box) := (2*B.u*B.v).log2+1

def read (B : Box) (r : ℚ) : ℕ := if r<B.middle then 16 else 18

lemma read_eq (B : Box) (r : ℚ) : B.read r=B.predict r := by
  simp only [read,predict,Rat.cast_lt]

lemma Unit.bits_iff (h : Unit B) :
    1/(2:ℝ)^n < B.radius ↔ B.bits≤n := by
  have hu := h.u
  have hv := h.v
  have hx : 0<2*B.u*B.v := by positivity
  rw [Box.radius,one_div_lt_one_div (by positivity) (by positivity),bits,Nat.succ_le_iff,
    Nat.log2_lt hx.ne']
  norm_cast

theorem Ready.cost (h : Ready D d B) (i : Diagram d a b c) (hg : 0<G) :
    Possible G D (1/(2:ℝ)^n) ↔ B.bits≤n :=
  (h.sharp i hg).trans h.toUnit.bits_iff

theorem Ready.read_ok (h : Ready D d B) (i : Diagram d a b c)
    (hM : Input G q M) (hq : q.den≤D) (hn : B.bits≤n)
    (hp : |p-q|≤1/(2:ℚ)^n) : price M (B.read p) := by
  rw [read_eq]
  apply h.predicts i (h.toUnit.bits_iff.mpr hn) hM hq
  have hw := (Rat.cast_le (K:=ℝ)).mpr hp
  simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_div,Rat.cast_one,
    Rat.cast_pow,Rat.cast_ofNat] using hw

theorem Ready.upper (h : Ready D d B) (hn : D≤2^n) : B.bits≤2*n+2 := by
  have hu := h.u
  have hv := h.v
  rw [bits,Nat.succ_le_iff,Nat.log2_lt (by positivity)]
  calc
    2*B.u*B.v ≤ 2*2^n*2^n := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (h.u_bound.trans hn)) (h.v_bound.trans hn)
    _ = 2^(2*n+1) := by rw [pow_succ,show 2*n=n+n by omega,pow_add]; ring
    _ < 2^(2*n+2) := by gcongr <;> omega

end Box

end Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
end ThreeBody.Space
