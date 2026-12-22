import IsoCoverTransport

/-! Values of the coordinate and the two pole terms. -/
namespace Three.IsoCover
noncomputable section
open IsoResidue IsoGlobal LinePole LogPole LineField Locus Polynomial LineValue ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K}
  {p : K[X]} {x y A H : E} {N : ℕ} {c : ℕ → E} {a b h u v r s w : K}


variable (t : LineField.Chart φ D Z δ)
include t

lemma at_gap (w u : K) : Value (place t w) (gap φ u) (w-u) := by
  rw [gap,map_sub]
  exact (at_x t w).sub (at_c t w u)

lemma at_base (n : w≠0) (a b : K) : Value (place t w) (base φ a b) (read a b w) :=
  (at_c t w a).add ((at_c t w b).mul ((at_x t w).add ((at_x t w).inv n)))

lemma at_pair (n : w≠u) (j : w≠v) (r : K) :
    Value (place t w) (pair φ u v r) (r*w/((w-u)*(w-v))) :=
  ((at_c t w r).mul (at_x t w)).div ((at_gap t w u).mul (at_gap t w v))
    (mul_ne_zero (sub_ne_zero.mpr n) (sub_ne_zero.mpr j))

lemma at_pole (n : u≠v) (r : K) :
    Value (place t u) (gap φ u*pair φ u v r) (r*u/(u-v)) := by
  rw [pair,←div_div,←mul_div_assoc,mul_div_cancel₀ _ (nz_gap t.inj _)]
  exact ((at_c t u r).mul (at_x t u)).div (at_gap t u v) (sub_ne_zero.mpr n)

lemma at_sum (n : u≠v) (r : K) (g : Value (place t u) x w) :
    Value (place t u) (gap φ u*(pair φ u v r+x)) (r*u/(u-v)) := by
  have q := (at_gap t u u).mul g
  rw [sub_self,zero_mul] at q
  have z := (at_pole t n r).add q
  rwa [add_zero,←mul_add] at z

lemma at_simple (n : u≠v) (j : u≠0) (l : r≠0) (g : Value (place t u) x w) :
    Simple (place t u).S (gap φ u) (pair φ u v r+x) := by
  have m:=at_sum t n r g
  have e:=div_ne_zero (mul_ne_zero l j) (sub_ne_zero.mpr n)
  exact ⟨right_ne_zero_of_mul (m.ne e),m.reg,m.unit e⟩
end
end Three.IsoCover
