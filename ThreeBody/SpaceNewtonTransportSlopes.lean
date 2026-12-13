module

public import ThreeBody.SpaceNewtonTransportEdge

/-! # Certifying all three pair responses throughout one interval. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Transport

variable {ι : Type} [Fintype ι] {K S m n₀ : ℕ}

open Local Search
variable {L : Law} {M₀ : Masses} {B₀ B₁ : Box} {g : Panel} {μ : E} {H : Square}
  {r δ ε γ eQ eV T : ℚ}
variable {b : Bundle} {ξ : Axis → ℝ} {η : ℚ}
variable {U W Z : Vec} {p q : Coeff} {l l' : Lines} {R : ℕ} {c : Column}

def scaled (R : ℕ) (l : Lines) (x : ℝ) := ((R:ℝ)^2)⁻¹ • lines l x

lemma gap_norm (R : ℕ) (l : Lines) (hx : x ∈ Icc (0:ℝ) 1) :
    ‖curve R (directed l) x‖ ≤ 2*((radius l:ℝ)/R) := by
  have hn : ‖curve R l x - 0‖ ≤ (radius l:ℝ)/R := by
    rw [sub_zero,curve,norm_smul,Real.norm_of_nonneg (by positivity),div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (lines_bound l hx) (by positivity)
  rw [directed_eq]
  simpa only [show gaps (0:Triple3) = 0 by simp [gaps],sub_zero] using gaps_close hn

lemma pole_estimate (hr : 0 < g.scale) (hd : 0 < g.gap)
    (he : g.gap ≤ r) (ha : pairChecks g.scale r g.pos g.poles = true)
    (hx : x ∈ Icc (0:ℝ) 1) :
    ‖pulls (curve g.scale g.pos x) - scaled g.scale (model g.pos g.poles) x‖ ≤ (poleFee g:ℝ) := by
  have h := force_cost hr ha (by exact_mod_cast hd : 0 < (g.gap:ℝ)) (by exact_mod_cast he) hx
  rw [poleFee,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_pow,Rat.cast_natCast,
    Rat.cast_natCast]
  exact h.trans (div_le_div_of_nonneg_right (by exact_mod_cast Swift.total_le _ _ _) (by positivity))

lemma change_estimate (hr : 0 < g.scale) (hd : 0 < g.gap)
    (hp : Apart (curve g.scale g.pos x) g.gap)
    (ha : ‖pulls (curve g.scale g.pos x) - scaled g.scale (model g.pos g.poles) x‖ ≤ (r:ℝ))
    (hx : x ∈ Icc (0:ℝ) 1) (c : Column) :
    ‖change (curve g.scale g.pos x) (curve g.scale c.pos x) -
      scaled g.scale (effect g c) x‖ ≤ (changeFee g c r:ℝ) := by
  have h := show 0 < (g.gap:ℝ) by exact_mod_cast hd
  have ho : pulls (curve g.scale g.pos x) =
      let u := curve g.scale (directed g.pos) x
      (pull u.1,pull u.2.1,pull u.2.2) := by simp only [directed_eq]; rfl
  rw [ho] at ha
  obtain ⟨a₁,a₂,a₃⟩ := split_bound ha
  obtain ⟨h₁,h₂,h₃⟩ := split_bound (gap_norm g.scale c.pos hx)
  unfold Apart at hp
  change (g.gap:ℝ) ≤ ‖(gaps (curve g.scale g.pos x)).1‖ ∧ (g.gap:ℝ) ≤ ‖(gaps (curve g.scale g.pos x)).2.1‖ ∧
    (g.gap:ℝ) ≤ ‖(gaps (curve g.scale g.pos x)).2.2‖ at hp
  rw [←directed_eq] at hp
  simp only [change,←directed_eq,changeFee,Rat.cast_div,Rat.cast_mul,Rat.cast_add,
    Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat]
  apply join_bound
  · exact one_column hr h hp.1 h₁ a₁ (le_max_left _ _) hx
  · exact one_column hr h hp.2.1 h₂ a₂ (le_max_of_le_right (le_max_left _ _)) hx
  exact one_column hr h hp.2.2 h₃ a₃ (le_max_of_le_right (le_max_right _ _)) hx

end Transport

end Newton

end ThreeBody.Space
