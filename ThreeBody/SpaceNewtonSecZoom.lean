module

public import ThreeBody.SpaceNewtonSecLength

/-! # Rational charges for the parameter variation of one true minimum. -/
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

/-- Maximum displacement of a zero from its panel midpoint. -/
def width (R : ℕ) (g : Sheet) (p : Target) : ℚ := p.et / g.short R

/-- Two series samples and the charge from the signed derivative of the area identity. -/
def rayFee (R m : ℕ) (g : Sheet) (r : Bill) (p : Target) : ℚ :=
  let f := diff (optic g p.label)
  let ρ := width R g p
  (sample R f [] + 16*ρ) + 16*(sampleRate R f [] + ρ) +
    10^8*g.layout.error R + 140*room R m g r

def lag (C : Setup) (m : ℕ) (g : Sheet) (r : Bill) (p : Target) : ℚ :=
  rayFee C.size m g r p / (monitor C g r p.label).slope

def timeFee (C : Setup) (m : ℕ) (g : Sheet) (r : Bill) (p : Target) : ℚ :=
  lag C m g r p + width C.size g p

def distFee (C : Setup) (m : ℕ) (g : Sheet) (r : Bill) (p : Target) : ℚ :=
  34 * lag C m g r p + 100000*(g.layout.error C.size + 132*room C.size m g r) +
    (sampleRate C.size (optic g p.label) p.dist + width C.size g p)

def Zoom (C : Setup) (m : ℕ) (g : Sheet) (r : Bill) (p : Target) (η : ℚ) : Prop :=
  room C.size m g r ≤ 1 ∧ Narrow C.size (diff (optic g p.label)) 16 ∧
    Narrow C.size (diff (diff (optic g p.label))) 16 ∧
    timeFee C m g r p ≤ η ∧ distFee C m g r p ≤ η

instance (C : Setup) (m : ℕ) (g : Sheet) (r : Bill) (p : Target) (η : ℚ) :
    Decidable (Zoom C m g r p η) := by unfold Zoom; infer_instance

/-- The secant bound for a radial zero uses an absolute lower slope. -/
lemma root_shift {U₀ V₀ A₁ : ℝ → E} (H : PairLaw U₀ V₀ A₁)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, d ≤ slopePair U₀ V₀ A₁ t)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hz : radialPair U₀ V₀ x = 0) :
    d*|x-y| ≤ |radialPair U₀ V₀ y| := by
  rcases lt_trichotomy x y with hh|hh|hh
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr hh)]
    have h := ramp H hm hx.1 hh hy.2
    rw [hz,sub_zero] at h
    exact h.trans (le_abs_self _)
  · simp [hh]
  rw [abs_of_pos (sub_pos.mpr hh)]
  have h := ramp H hm hy.1 hh hx.2
  rw [hz,zero_sub] at h
  exact h.trans (neg_le_abs _)

end Ribbon.Sec

end Newton

end ThreeBody.Space
