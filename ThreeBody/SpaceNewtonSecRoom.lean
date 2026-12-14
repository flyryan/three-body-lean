module

public import ThreeBody.SpaceNewtonSecSpin

/-! # Shared edge budgets for position and panel-scaled velocity. -/
@[expose] public section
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

def room (R m : ℕ) (g : Sheet) (r : Bill) : ℚ := mult (m+1)*(r.dq+g.short R*r.dv)

lemma edge_room {θ K : ℝ} (i : Pair) (h : Bound θ K K P Q) :
    Bound θ (2*K) (2*K) (edge i P) (edge i Q) := by
  refine ⟨edge_le i h.left,edge_le i h.right,?_⟩
  rw [←edge_sub,mul_assoc]
  exact edge_le i h.rise

include hg hc hl hn HF HG hx hy hb in
theorem roomed (hd : x ≠ y) (i : Pair) (ht : t ∈ Icc (0:ℝ) 1) :
    let L := 2*(room C.size m g r₁:ℝ)
    (Bound |x-y| L L (edge i (off C.size b₁ g x F t)) (edge i (off C.size b₁ g y G t))) ∧
    (Bound |x-y| L L (edge i (rate C.size b₁ g x F t)) (edge i (rate C.size b₁ g y G t))) := by
  have hq := q_bound hg hc hl hn HF HG hx hy hb hd ht
  have hv := v_bound hg hc hl hn HF HG hx hy hb hd ht
  have h₁ := hq.pos
  have h₂ := hv.pos
  have h₃ := mult_next m
  have h₄ := mul_le_mul_of_nonneg_right h₃ h₁
  have h₅ := mul_le_mul_of_nonneg_right h₃ h₂
  dsimp only
  constructor
  · apply edge_room
    apply hq.weaken (abs_nonneg _)
    all_goals
      simp only [room,spread,Rat.cast_mul,Rat.cast_add]
      linarith only [h₁,h₂,h₄,h₅]
  apply edge_room
  apply hv.weaken (abs_nonneg _)
  all_goals
    simp only [room,strideFee,Rat.cast_mul,Rat.cast_add]
    linarith only [h₁,h₂,h₄,h₅]

noncomputable def link (R : ℕ) (b : Anchor) (g : Sheet) (i : Pair) (x : ℝ)
    (F : ℝ → Triple3) := approach F i (b.time R x) (timeValue R g.span x)
noncomputable def flow (R : ℕ) (b : Anchor) (g : Sheet) (i : Pair) (x : ℝ)
    (F : ℝ → Triple3) := measuredVelocity F i (b.time R x) (timeValue R g.span x)

lemma link_eq (R : ℕ) (b : Anchor) (g : Sheet) (i : Pair) (x : ℝ)
    (F : ℝ → Triple3) (t : ℝ) :
    link R b g i x F t = separation R g i x t + edge i (off R b g x F t) := by
  unfold link approach off positionError separation
  rw [edge_sub,add_sub_cancel]

lemma flow_eq (R : ℕ) (b : Anchor) (g : Sheet) (i : Pair) (x : ℝ)
    (F : ℝ → Triple3) (t : ℝ) :
    flow R b g i x F t = relspeed R g i x t + edge i (rate R b g x F t) := by
  unfold flow measuredVelocity rate velocityError relspeed
  rw [edge_sub,add_sub_cancel]

end Ribbon.Sec

end Newton

end ThreeBody.Space
