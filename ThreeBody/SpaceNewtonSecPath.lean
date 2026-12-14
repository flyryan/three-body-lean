module

public import ThreeBody.SpaceNewtonSecCompare

/-! # Uniform bounds between two distinct trajectories at every intermediate panel time. -/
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

def spread (m : ℕ) (r : Bill) : ℝ := (mult (m+1):ℝ)*r.dq
def strideFee (R m : ℕ) (g : Sheet) (r : Bill) : ℝ :=
  (g.short R:ℝ)*(((mult (m+1):ℝ)-1)*r.dv)

include hg hc hl hn HF HG hx hy hb

theorem along (hd : x ≠ y) (ht : t ∈ Icc (0:ℝ) 1) :
    let k := C.size
    ‖off k b₁ g x F t-off k b₁ g y G t‖ ≤ spread m r₁ * |x-y| ∧
    ‖rate k b₁ g x F t-rate k b₁ g y G t‖ ≤ strideFee k m g r₁ * |x-y| := by
  let R := C.size
  let p := fee C m b₁ g r₁
  let a := off R b₁ g x F - off R b₁ g y G
  let j := rate R b₁ g x F - rate R b₁ g y G
  let w := kick M R b₁ g x F - kick M R b₁ g y G
  have hk := hc.paid.budget
  have hp := hk.pos
  have hv := hk.vel
  simp only [floorBill,Bill.limit,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,
    abs_of_pos hg.fence.positive] at hp hv
  have hq : spread m r₁ ≤ 1 := by unfold spread; exact_mod_cast hc.small
  refine inspect (f:=a) (v:=j) (w:=w) (p:=p) hk.limit hp hv hq (abs_nonneg _)
    ((off_cont HF _ _ _ _).sub (off_cont HG _ _ _ _)) (open_q hg hc hx hy hb hd)
    (open_v hg hc hx hy hb) ?_ ht
  intro u hu hz
  have h₁ := (hg.tube hl hn HF hx hb.head hu).position.le
  have h₂ := (hg.tube hl hn HG hy hb.tail hu).position.le
  have h₃ := hg.fence.derivatives hl hn HF hx (in_unit hu) h₁
  have h₄ := hg.fence.derivatives hl hn HG hy (in_unit hu) h₂
  exact ⟨h₃.1.sub h₄.1,h₃.2.1.sub h₄.2.1,
    charge_ok hg.fence hc.smooth hl hn hx hy (in_unit hu) h₁ h₂ hz⟩

theorem q_bound (hd : x ≠ y) (ht : t ∈ Icc (0:ℝ) 1) :
    Bound |x-y| r₁.dq (spread m r₁)
      (off C.size b₁ g x F t) (off C.size b₁ g y G t) :=
  ⟨(hg.tube hl hn HF hx hb.head ht).position.le,
    (hg.tube hl hn HG hy hb.tail ht).position.le,(along hg hc hl hn HF HG hx hy hb hd ht).1⟩

theorem v_bound (hd : x ≠ y) (ht : t ∈ Icc (0:ℝ) 1) :
    Bound |x-y| ((g.short C.size:ℝ)*r₁.dv) (strideFee C.size m g r₁)
      (rate C.size b₁ g x F t) (rate C.size b₁ g y G t) :=
  ⟨(hg.tube hl hn HF hx hb.head ht).velocity,(hg.tube hl hn HG hy hb.tail ht).velocity,
    (along hg hc hl hn HF HG hx hy hb hd ht).2⟩

end Ribbon.Sec

end Newton

end ThreeBody.Space
