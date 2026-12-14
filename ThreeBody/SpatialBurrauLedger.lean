module

public import ThreeBody.SpaceNewtonRadixGlobal
public import ThreeBody.SpatialBurrauFinalEllipse

/-! # From the kernel ledger to an ellipse and explicit physical statements -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Newton.Radix
open ThreeBody.Space.Burrau (Permanent Nearby ReachesBox)

lemma witness_radius : ((1/(2:ℚ)^1200:ℚ):ℝ) ≤ 1/65536 := by
  push_cast
  exact one_div_le_one_div_of_le (by norm_num)
    (le_trans (by norm_num : (65536:ℝ) ≤ 2^16)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : (16:ℕ) ≤ 1200)))

theorem Ledger.ellipse (h : Ledger release Burrau.terminal) :
    ∃! F, Permanent Seven.initial 0 F ∧ ∃ A B, ThreeBody.Space.Burrau.Follows F 72 A B :=
  ReachesBox.ellipse (ε:=1/(2:ℚ)^1200) (fun H hb => h.near H hb)
    (Nearby.base (by positivity) witness_radius)

theorem Ledger.ellipse_spatial (h : Ledger release Burrau.terminal)
    (hp : Family.Box9 (1/2^1200) Q Seven.initial)
    (hv : Family.Box9 (1/2^1200) V 0) :
    ∃! F, Permanent Q V F ∧ ∃ A B, ThreeBody.Space.Burrau.Follows F 72 A B := by
  apply ReachesBox.ellipse (ε:=1/(2:ℚ)^1200) (fun H hb => h.near H hb)
  exact ⟨witness_radius,by push_cast; exact hp,by push_cast; exact hv⟩

/-- The exact release, with all three pairwise distances written out. -/
theorem Ledger.pythagorean (h : Ledger release Burrau.terminal) :
    ∃! F : ℝ → Triple3, F 0 = Seven.initial ∧ deriv F 0 = 0 ∧
      (∀ t, HasDerivAt F (deriv F t) t ∧
        HasDerivAt (deriv F) (Seven.masses.accel (F t)) t) ∧
      (∀ t, 1/2500 ≤ ‖(F t).2.1-(F t).1‖ ∧
        1/2500 ≤ ‖(F t).2.2-(F t).2.1‖ ∧ 1/2500 ≤ ‖(F t).2.2-(F t).1‖) ∧
      (∃ K : ℝ, ∀ t, ‖(F t).2.2-(F t).2.1‖ ≤ K) ∧
      Tendsto (fun t => ‖(F t).2.1-(F t).1‖) atTop atTop ∧
      Tendsto (fun t => ‖(F t).2.2-(F t).1‖) atTop atTop ∧
      Tendsto (fun t => ‖(F t).1-(1/9:ℝ) • ((4:ℝ) • (F t).2.1+(5:ℝ) • (F t).2.2)‖)
        atTop atTop := by
  obtain ⟨F,hf,_⟩ := h.forever
  refine ⟨F,⟨hf.newton.1,hf.newton.2.1,fun t => hf.newton.2.2 t (mem_univ _),
    hf.clearance,hf.bound,hf.separates.1,hf.separates.2,hf.leaves⟩,?_⟩
  intro G hg
  have hn : ThreeBody.Space.Burrau.Moving Seven.initial 0 univ G :=
    ⟨hg.1,hg.2.1,fun t _ => hg.2.2.1 t⟩
  exact funext fun t => hf.unique isOpen_univ isPreconnected_univ (mem_univ _) hn (mem_univ t)

end Newton.Radix

end ThreeBody.Space
