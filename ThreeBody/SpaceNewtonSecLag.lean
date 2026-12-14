module

public import ThreeBody.SpaceNewtonSecRoot

/-! # Uniform control of the physical timing error and displacement of the moving edge. -/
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

include hg hc hl hn HF HG hx hy hb hd hz hh ht hs

theorem time_change (hsync : p₀.sync b₁ g) :
    |(call C.size b₁ g x t - timeValue C.size p₀.time x) -
      (call C.size b₁ g y s - timeValue C.size p₀.time y)| ≤ (η:ℝ) * |x-y| := by
  have hr := root_change hg hc hl hn HF HG hx hy hb hd hz hh ht hs
  have hu := clock_sec hg.fence hc.smooth hx hy
  have hv : Bound |x-y| (width C.size g p₀) (lag C m g r₁ p₀) (t-1/2) (s-1/2) :=
    scal ht.near hs.near (by rwa [sub_sub_sub_cancel_right])
  have h₀ := (Rat.cast_le (K:=ℝ)).mpr hz.2.2.2.1
  rw [timeFee,Rat.cast_add] at h₀
  have hw := (hu.mul hv).rise
  rw [Real.norm_eq_abs,one_mul,one_mul,add_comm (width C.size g p₀:ℝ)] at hw
  rw [Target.synced (p:=p₀) (b₁:=b₁) (g:=g) hsync _ hx,
      Target.synced (p:=p₀) (b₁:=b₁) (g:=g) hsync _ hy,
      call,call,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,←mul_sub,←mul_sub]
  exact hw.trans (mul_le_mul_of_nonneg_right h₀ (abs_nonneg _))

lemma link_move :
    |‖link C.size b₁ g p₀.label x F t‖-‖link C.size b₁ g p₀.label x F s‖| ≤
      (34 * (lag C m g r₁ p₀:ℝ)) * |x-y| := by
  have hr := root_change hg hc hl hn HF HG hx hy hb hd hz hh ht hs
  let i := p₀.label
  have hw := (hg.resolved hl hn HF hx hb.head i).1.law
  have hk : (room C.size m g r₁:ℝ) ≤ 1 := by exact_mod_cast hz.1
  have hv (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
      ‖flow C.size b₁ g i x F a‖ ≤ 34 := by
    have hn' := (roomed hg hc hl hn HF HG hx hy hb hd i ha).2.left
    have hm : ‖relspeed C.size g i x a‖ ≤ 32 :=
      (edges i (soft hg.fence.size hc.smooth.atv hx hy (in_unit ha))).left
    rw [flow_eq]
    exact (norm_add_le _ _).trans (by linarith only [hn',hm,hk])
  have he := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a ha => (hw.vel a ha).hasDerivWithinAt) hv (Ioo_subset_Icc_self hs.interior)
      (Ioo_subset_Icc_self ht.interior)
  rw [mul_assoc]
  exact (abs_norm_sub_norm_le _ _).trans (he.trans (mul_le_mul_of_nonneg_left hr (by norm_num)))

end Ribbon.Sec

end Newton

end ThreeBody.Space
