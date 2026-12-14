module

public import ThreeBody.SpaceNewtonSecLag

/-! # Secant estimates for both observed scalars at the moving minimum. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon.Sec

open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}
variable {p₀ : Target} {ts : List Target}
variable {G : ℝ → Triple3} {Y₀ : ℝ} {r₂ : Bill}

variable {f f₁ f₂ : ℝ → ℝ → ℝ} {A₀ : Code}

variable (hg : Paid C b₁ g r₁) (hc : Checked C m b₁ g r₁) (hl : C.model.Matches M₀)
  (hn : Tight.Nearby C.model C.perturb M) (HF : Dynamics M F) (HG : Dynamics M G)
  (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hb : Together C.size m b₁ x y F G)

variable {η : ℚ}
variable (hd : x ≠ y) (hz : Zoom C m g r₁ p₀ η)
  (hsync : p₀.sync b₁ g)
  (hh : (monitor C g r₁ p₀.label).Hit p₀ (g.short C.size) (g.long C.size))

variable (ht : Root C.size b₁ g p₀ x F t) (hs : Root C.size b₁ g p₀ y G s)

include hg hc hl hn HF HG hx hy hb hd hz hh ht hs in
theorem dist_change :
    |(distance F p₀.label (call C.size b₁ g x t) - timeValue C.size p₀.dist x) -
      (distance G p₀.label (call C.size b₁ g y s) - timeValue C.size p₀.dist y)| ≤
        (η:ℝ)*|x-y| := by
  have h₁ := link_move hg hc hl hn HF HG hx hy hb hd hz hh ht hs
  have hu := Ioo_subset_Icc_self hs.interior
  have h₂ := length_error hg hc hl hn HF HG hx hy hb hd p₀.label hu hz.1
  have h₃ := moving (optic g p₀.label) p₀.dist hg.fence.size hz.2.1 hx hy hu hs.near
  have h₄ := (h₂.add h₃).rise
  rw [sub_add_sub_cancel,sub_add_sub_cancel,Real.norm_eq_abs] at h₄
  have he := (Rat.cast_le (K:=ℝ)).mpr hz.2.2.2.2
  simp only [distFee,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat] at he
  have h₅ := (abs_add_le _ _).trans (add_le_add h₁ h₄)
  rw [←add_mul,←add_assoc,←add_sub_assoc,sub_add_sub_cancel] at h₅
  exact h₅.trans (mul_le_mul_of_nonneg_right he (abs_nonneg _))

structure Duo (R : ℕ) (p : Target) (η : ℚ) (F G : ℝ → Triple3) (x y t s : ℝ) : Prop where
  time : |(t - timeValue R p.time x) - (s - timeValue R p.time y)| ≤ (η:ℝ)*|x-y|
  dist : |(distance F p.label t - timeValue R p.dist x) -
          (distance G p.label s - timeValue R p.dist y)| ≤ (η:ℝ)*|x-y|

include hg hc hl hn HF HG hx hy hb hd hz in
theorem paired (hv : confirmed C b₁ g r₁ p₀ = true) :
    let R := C.size
    let a := b₁.after g r₁.dq r₁.dv
    ∃ t ∈ Ioo (b₁.time R x) (a.time R x), ∃ s ∈ Ioo (b₁.time R y) (a.time R y),
      p₀.Meets R F x t ∧ p₀.Meets R G y s ∧ Duo R p₀ η F G x y t s := by
  obtain ⟨h₀,h₁⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1
  obtain ⟨t,ht⟩ := find_root hg hl hn HF hx h₀ h₁ hb.head
  obtain ⟨s,hs⟩ := find_root hg hl hn HG hy h₀ h₁ hb.tail
  exact ⟨_,ht.inside (hg.fence.span_pos hx) _ _,_,hs.inside (hg.fence.span_pos hy) _ _,
    ht.meet,hs.meet,time_change hg hc hl hn HF HG hx hy hb hd hz h₁ ht hs h₀,
    dist_change hg hc hl hn HF HG hx hy hb hd hz h₁ ht hs⟩

end Ribbon.Sec

end Newton

end ThreeBody.Space
