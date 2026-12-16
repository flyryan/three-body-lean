module

public import ThreeBody.SpatialSplitSearchExact

/-! # How the computed interval classifies any physical realization -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace SplitSearch
open Rarity.Arc Rarity.MassBand Rarity.MassProbe
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}
variable {m D X R : ℝ}
variable {L H P U A B J : ℕ}

variable {α : ℚ}

/-- A single run suffices for all splits with the same heavy mass and
the same number of light mass units. The heavy mass can be rational. -/
theorem classify (hn : 2≤n) (hd : n≤10^60) (ha : (n:ℝ)≤α) (hu : (α:ℝ)/n≤MassBand.cap)
    (hj : j≤n/2) (hw : 0<w) (h₁ : M.m₁=(α:ℝ)*w) (h₂ : M.m₂=(j:ℝ)*w)
    (h₃ : M.m₃=((n-j:ℕ):ℝ)*w) :
    (price M 16 ↔ j∉interval (solve α n)) ∧
    (price M 18 ↔ j∈interval (solve α n)) := by
  classical
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hq : 1≤(α:ℝ)/n := (one_le_div hp).mpr ha
  have hv : M.m₁=(α:ℝ)/n*(n*w) := by rw [←mul_assoc,div_mul_cancel₀ _ hp.ne',h₁]
  have hh := scaled_order hw h₁ h₂ h₃
  have hj' : 0<j := by
    by_contra! he
    have ht := M.h₂
    rw [h₂,show j=0 by omega] at ht
    norm_num at ht
  obtain ⟨hm,_⟩ := read_masses (show 0<n by omega) (by omega) hw hq hv h₂ h₃
  have h₄ : price M 18 ↔ j∈interval (solve α n) := by
    rw [←exact_set hn hd ha hu M.grav hw,choices,Finset.mem_filter,Finset.mem_range,
      and_iff_right (show j<n+1 by omega),equivalent hn ha M.grav hw hj' hj,exact_query]
    exact ⟨unique_order hh,fun he => he ▸ hh⟩
  refine ⟨?_,h₄⟩
  rw [←h₄]
  refine ⟨?_,fun h => Classical.byContradiction fun he => h (MassBand.longer (zero_lt_one.trans_le hq) hu hm he)⟩
  intro u v
  have := unique_order u v
  omega

end SplitSearch
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
