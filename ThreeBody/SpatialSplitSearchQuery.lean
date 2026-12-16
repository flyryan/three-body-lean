module

public import ThreeBody.SpatialSplitSearchPivot

/-! # One query is the exact order test for the three integer mass units -/
@[expose] public section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace SplitSearch
open Rarity.Arc Rarity.MassBand Rarity.MassProbe
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}
variable {m D X R : ℝ}
variable {L H P U A B J : ℕ}

open ThreeBody.Space.RootSigns.Classify (order order_ok)
open Transfer (part)

def query (a : ℚ) (n j : ℕ) : Bool := decide (order a (j:ℚ) ((n-j:ℕ):ℚ) = 18)

lemma exact_query (a : ℚ) (n j : ℕ) : query a n j=true ↔ order a (j:ℚ) ((n-j:ℕ):ℚ) = 18 := by
  simp [query]

variable {α : ℚ}

lemma make_mass (hn : 2≤n) (ha : (n:ℝ)≤α) (hl : 0<j) (hu : j≤n/2) :
    ∃ M : Masses, ratio (heaviest M)=(α:ℝ)/n ∧ fractionOf M=part n j ∧
      price M (order α (j:ℚ) ((n-j:ℕ):ℚ)) := by
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hj : 0<n-j := by omega
  have hq : 1≤(α:ℝ)/n := (one_le_div hp).mpr ha
  let T : Masses := ⟨(α:ℝ),j,(n-j:ℕ),1,hp.trans_le ha,by positivity,by positivity,one_pos⟩
  have h₁ : T.m₁=α := rfl
  have h₂ : T.m₂=((j:ℚ):ℝ) := by simp [T]
  have h₃ : T.m₃=(((n-j:ℕ):ℚ):ℝ) := by simp [T]
  have h₄ : T.m₁=α/n*((n:ℝ)*1) := by rw [mul_one,div_mul_cancel₀ _ hp.ne',h₁]
  obtain ⟨hx,hy⟩ := read_masses (j:=j) (show 0<n by omega) (by omega)
    one_pos hq h₄ (by simp [T]) (by simp [T])
  exact ⟨T,hx,hy,order_ok h₁ h₂ h₃⟩

lemma at_order (hn : 2≤n) (ha : (n:ℝ)≤α) (hl : 0<j) (hu : j≤n/2) :
    ∃ M : Masses, ratio (heaviest M)=(α:ℝ)/n ∧ fractionOf M=part n j ∧
      (query α n j=true ↔ price M 18) := by
  obtain ⟨M,h₁,h₂,h₃⟩ := make_mass hn ha hl hu
  refine ⟨M,h₁,h₂,?_⟩
  rw [exact_query]
  exact ⟨fun he => he ▸ h₃,unique_order h₃⟩

end SplitSearch
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
