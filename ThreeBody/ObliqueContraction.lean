module

public import ThreeBody.ObliqueCompareAngle

/-! # Collapse of the synchronized distance under an explicit smallness test -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

namespace Binary

variable {P Q : Branch} {a : ℝ → ℝ} {T ε s lam K L : ℝ}

namespace Bound
variable (N : Bound P Q a T ε s lam K L)
include N

lemma angle_span {x : ℝ} (ht : t ∈ Ioo 0 T) (hx : x ∈ Ioo 0 T) :
    |P.C t - Q.C t| ≤ |P.C x - Q.C x| + 2*angleCost s lam K * ε^3 * L := by
  have h₁ := (abs_sub _ _).trans (add_le_add (N.angle_change ht) (N.angle_change hx))
  rw [sub_sub_sub_cancel_right] at h₁
  have h₂ := (abs_add_le _ _).trans (add_le_add h₁ (le_refl |P.C x - Q.C x|))
  rw [sub_add_cancel] at h₂
  exact h₂.trans_eq (by ring)

lemma pointwise (ht : t ∈ Ioo 0 T) :
    3*lam * delta P Q a t ≤ (lam + ε^3 * cost s lam K) * L := by
  obtain ⟨x,hx,hc⟩ := N.witness
  have ha := (N.gap _ ht).1
  have hh := (div_le_iff₀ (sq_pos_of_pos ha)).mpr (N.spin_bound ht)
  have hd := add_le_add (add_le_add (add_le_add (N.angle_span ht hx)
    (N.r_bound ht)) (N.v_bound ht)) hh
  have hl := N.grav
  have hb := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 3*lam)
  unfold delta cost
  linarith only [hb,hc]

lemma shrink :
    3*lam * distance P Q a T ≤ (lam + ε^3 * cost s lam K) * L := by
  have hl := N.grav
  have hp : 0 < 3*lam := by positivity
  rw [mul_comm (3*lam),← le_div_iff₀ hp]
  apply N.distance_le
  intro t ht
  rw [le_div_iff₀ hp,mul_comm]
  exact N.pointwise ht

lemma agree (hz : L = 0) (ht : t ∈ Ioo 0 T) :
    P.C t = Q.C t ∧ P.r t = Q.r t ∧ P.v t = Q.v t ∧
      P.H t = Q.H t ∧ P.u t = Q.u t := by
  have hc := N.C_bound ht
  have hr := N.r_bound ht
  have hv := N.v_bound ht
  have hh := N.spin_bound ht
  have hu := N.clock_bound ht
  simp only [hz,mul_zero,zero_mul,abs_nonpos_iff,sub_eq_zero] at hc hr hv hh hu
  rw [ratio,div_eq_iff (N.right.speed _ ht).ne',one_mul] at hu
  exact ⟨hc,hr,hv,hh,hu⟩

lemma identical (hz : L = 0) : Identical P Q T := by
  obtain ⟨x,hx,hx'⟩ := exists_between N.time
  have hi : x ∈ Ioo 0 T := ⟨hx,hx'⟩
  have hh := N.angle_change hi
  rw [(N.agree hz hi).1,sub_self,zero_sub,abs_neg,hz,mul_zero,
    abs_nonpos_iff,sub_eq_zero] at hh
  exact ⟨hh,fun _ h => N.agree hz h⟩

end Bound

theorem Pair.rigid (N : Pair P Q a T ε s lam K) (hs : 0 < s) (hl : 0 < lam)
    (he : ε^3 ≤ 1) (hc : ε^3 * cost s lam K < 2*lam) : Identical P Q T := by
  have B : Bound P Q a T ε s lam K (distance P Q a T) :=
    ⟨N,hs,hl,he,N.distance_nonneg,fun _ h => N.site_limit h⟩
  apply B.identical
  rcases N.distance_nonneg.eq_or_lt with hz | hp
  · exact hz.symm
  have hh : lam + ε^3 * cost s lam K < 3*lam := by linarith only [hc]
  exact False.elim ((mul_lt_mul_of_pos_right hh hp).not_ge B.shrink)

end Binary

end ThreeBody.Release.Oblique
