module

public import ThreeBody.TiltExistence
public import ThreeBody.ReleaseCongruence

/-! # Equal masses and exact symmetry at first alignment -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Far
open Axis
variable {a b c d e h k u l n j z : ℝ} {ι : Type*} {L : Filter ι}

omit [InnerProductSpace ℝ E] in
lemma flip_distances (Q : Bodies E) :
    SameDistances Q (Relabel.flip Q) ↔ left Q = right Q := by
  simp only [SameDistances,leftGap,rightGap,Relabel.flip,left,right,norm_sub_rev Q.2.1 Q.2.2]
  exact ⟨fun h => h.1,fun h => ⟨h,trivial,h.symm⟩⟩

lemma same_masses (hm : M.m₂ = M.m₃) : Relabel.reverse M = M := by
  cases M
  dsimp at hm
  subst_vars
  rfl

omit [InnerProductSpace ℝ E] in
lemma same_field (hm : M.m₂ = M.m₃) (Q : Bodies E) :
    M.binding Q = M.binding (Relabel.flip Q) := by
  simp only [Masses.binding,Relabel.flip,norm_sub_rev Q.2.1 Q.2.2,hm]
  ring

/-- When the two masses are equal, equal arms at first alignment are equivalent
to equal arms at release. The implication back to release uses inverse uniqueness. -/
theorem equal_arms [CompleteSpace E] (hm : M.m₂ = M.m₃) (hq : triangle Q) :
    left (landing M Q) = right (landing M Q) ↔ left Q = right Q := by
  obtain ⟨q,v,h₀,H,hf⟩ := landing_spec M hq
  have G := flip_first H
  rw [same_masses hm] at G
  have he : M.energyOf (q 0) (v 0) = M.energyOf (Relabel.flip (q 0)) (Relabel.flip (v 0)) := by
    rw [H.rest,show Relabel.flip (0 : Bodies E) = 0 from rfl,Masses.energyOf,Masses.energyOf,
      same_field hm (q 0)]
  rw [← flip_distances,← flip_distances,← hf]
  conv_rhs => rw [← h₀]
  exact ⟨fun h => (H.recover G h he).2.1,fun h => (H.determined G h).2⟩

/-- The two distances from body one are equal exactly on this line in the
coordinates (initial separation ratio, starting cosine). -/
lemma isosceles (M : Masses) (hq : triangle Q) :
    left Q = right Q ↔ tilt M Q = -asymmetry M / 2 := by
  have hx := inner_pos hq
  have hr := radius_pos M hq
  have hd := squared_diff M hq
  obtain ⟨ha,_,hb⟩ := Sundman.lengths (Sundman.ordinary_triangle M hq)
  change 0 < left Q at ha
  change 0 < right Q at hb
  have hi : left Q = right Q ↔ left Q^2 - right Q^2 = 0 := by
    constructor
    · intro h; rw [h,sub_self]
    intro h
    nlinarith only [h,ha,hb]
  rw [hi,hd,mul_eq_zero,or_iff_right hx.ne',tilt,ratio]
  field_simp
  constructor <;> intro h <;> linarith only [h]

theorem equal_criterion [CompleteSpace E] (hm : M.m₂ = M.m₃)
    (hq : triangle Q) (hs : SmallPair (landing M Q)) :
    PairHit (landing M Q) ↔ cosine M Q = 0 := by
  obtain ⟨q,v,_,H,hf⟩ := landing_spec M hq
  have hl : lineup (landing M Q) := by rw [← hf]; exact H.line
  rw [hit_iff hl hs,equal_arms hm hq,isosceles M hq,tilt,asymmetry,hm,sub_self,zero_div,
    neg_zero,zero_div,div_eq_zero_iff,or_iff_left (ratio_pos M hq).ne']

theorem equal_unique [CompleteSpace E] (A : Axes E) (hm : M.m₂ = M.m₃) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ c : ℝ, |c| < 1 →
      (PairHit (landing M (place A M e c)) ↔ c = 0) := by
  filter_upwards [self_mem_nhdsWithin,uniform_endpoint E M] with e he hu c hc
  have hh := placed A M he hc
  rw [equal_criterion hm hh.1 (hu _ hh.1 hh.2.1).2,hh.2.2.1]

end Far

end ThreeBody.Release
