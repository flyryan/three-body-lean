module

public import ThreeBody.SpaceNewtonTightFold

/-! # A streaming finite-interval check with a rational terminal box. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Burrau
open Search Enclosures
variable {L : Law} {δ γ d₀ : ℚ} {B₀ B₁ B₂ : Box} {g : Panel} {gs : List Panel}

/-- Set the lower bound on all three mutual distances before checking the panels. -/
def step (L : Law) (δ γ : ℚ) (b : Box) (g : Panel) : Option Box :=
  if γ ≤ g.gap ∧ Tight.check L δ b g = true then some (g.after b) else none

/-- Use a compact printed terminal box in place of the final high-precision state. -/
def fits (b goal : Box) : Bool :=
  decide (b.time = goal.time ∧ b.eq + delta b.q goal.q ≤ goal.eq ∧
    b.ev + delta b.v goal.v ≤ goal.ev)

def accept (L : Law) (δ γ : ℚ) (b goal : Box) (gs : List Panel) : Bool :=
  match gs.foldlM (step L δ γ) b with
  | none => false
  | some last => fits last goal

lemma step_ok (hs : step L δ γ B₀ g = some B₁) :
    γ ≤ g.gap ∧ Tight.Valid L δ B₀ g ∧ B₁ = g.after B₀ := by
  unfold step at hs
  split at hs
  next h => exact ⟨h.1,Tight.check_ok h.2,(Option.some.inj hs).symm⟩
  contradiction

lemma fits_ok (hb : At B₁ D F) (hf : fits B₁ B₂ = true) : At B₂ D F := by
  obtain ⟨ht,hq,hv⟩ := of_decide_eq_true hf
  refine ⟨ht ▸ hb.mem,ht ▸ hb.ordinary,?_⟩
  unfold Holds
  rw [←ht]
  constructor
  · have he := (Rat.cast_le (K:=ℝ)).mpr hq
    rw [Rat.cast_add] at he
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add hb.close.1 (delta_ok _ _)).trans he)
  have he := (Rat.cast_le (K:=ℝ)).mpr hv
  rw [Rat.cast_add] at he
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hb.close.2 (delta_ok _ _)).trans he)

end Burrau

end Newton

end ThreeBody.Space
