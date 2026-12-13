module

public import ThreeBody.RayMatch

/-! # Size and inward speed when the two middle fractions coincide -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Cut
open ThreeBody.Uniform
variable {M : Masses} {x y a b c h r p v k T S t u : ℝ}

variable {P Q : Track}

namespace Match
variable (D : Match M h T S P Q)

lemma kinetic_split (M : Masses) (x p v : ℝ) :
    J M x * kinetic M x p v = (J M x*v - A M x*p)^2 +
      M.m₁*M.m₂*M.m₃*M.total*p^2 := by
  unfold kinetic J A C Masses.total
  ring

lemma moving (M : Masses) (x v : ℝ) (hp : 0 < p) : 0 < kinetic M x p v := by
  apply pos_of_mul_pos_right _ (J_pos M x).le
  rw [kinetic_split]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos
    (mul_pos (mul_pos (mul_pos M.h₁ M.h₂) M.h₃) M.total_pos) (sq_pos_of_pos hp))

lemma initial_size : P.r (D.sync 0) < Q.r 0 := by
  have hs := D.second.start
  have hl := D.first.conserved _ (D.domain _ hs)
  have hr := D.second.conserved _ hs
  rw [D.same _ hs] at hl
  rw [D.second.rest,D.second.still] at hr
  have hd := moving M (Q.x 0) (P.v (D.sync 0)) (D.speed hs)
  have h0 : kinetic M (Q.x 0) 0 0 = 0 := by simp [kinetic]
  rw [h0] at hr
  apply lt_of_mul_lt_mul_left _ D.first.energy.le
  have hh := hd.trans_eq hl
  have hp := mul_pos (show (0:ℝ) < 2 by norm_num) M.total_pos
  have ha := pos_of_mul_pos_right hh hp.le
  have hb := (mul_eq_zero.mp hr.symm).resolve_left hp.ne'
  linarith only [ha,hb]

lemma size (ht : t ∈ Icc 0 S) : P.r (D.sync t) < Q.r t := by
  let f (u : ℝ) := P.r (D.sync u)-Q.r u
  have hc : ContinuousOn f (Icc 0 S) :=
    (D.first.radius.comp D.continuous (fun _ h => D.domain _ h)).sub D.second.radius
  by_contra! hn
  have h0 : f 0 < 0 := sub_neg.mpr D.initial_size
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc ht.1 (hc.mono (Icc_subset_Icc_right ht.2))
    (show (0:ℝ) ∈ Icc (f 0) (f t) from ⟨h0.le,sub_nonneg.mpr hn⟩)
  have hw : u ∈ Icc 0 S := ⟨hu.1,hu.2.trans ht.2⟩
  have hpu : 0 < u := hu.1.lt_of_ne (by
    rintro rfl
    exact h0.ne he)
  exact D.apart _ ⟨D.after hw,(D.domain _ hw).2⟩ _ ⟨hpu,hw.2⟩ (D.same u hw) (sub_eq_zero.mp he)

lemma radial_order (ht : t ∈ Icc 0 S) (he : P.p (D.sync t) = Q.p t) : Q.v t < P.v (D.sync t) := by
  have ha := D.first.conserved _ (D.domain _ ht)
  have hb := D.second.conserved _ ht
  have hd := D.first.inward _ (D.domain _ ht)
  rw [D.same _ ht,he] at ha hd
  have hh := D.second.inward _ ht
  have hj := J_pos M (Q.x t)
  have hp := mul_pos (by norm_num : (0:ℝ)<2) M.total_pos
  have hl := mul_lt_mul_of_pos_left
    (sub_lt_sub_left (mul_lt_mul_of_pos_left (D.size ht) D.first.energy) (V M (Q.x t))) hp
  rw [← ha,← hb] at hl
  have hk := mul_lt_mul_of_pos_left hl hj
  rw [kinetic_split,kinetic_split,add_lt_add_iff_right] at hk
  apply lt_of_mul_lt_mul_left _ hj.le
  linarith only [(sq_lt_sq₀ hh hd).mp hk]

end Match

end ThreeBody.Release.Cut
