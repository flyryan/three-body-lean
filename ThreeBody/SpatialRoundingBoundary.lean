module

public import ThreeBody.SpatialShareNoise

/-! # Boundaries for direct rounding with halves rounded up -/
@[expose] public section
open Set
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
namespace Grid
open Rarity.Cut Rarity.Cut.Farey
variable {a b c d i j k n m D : ℕ} {q p l r u v : ℚ} {x y ε G : ℝ} {M : Masses}

/-- Distinct codes put an odd half-grid boundary in (l,r]. -/
lemma line (hr : 0≤r) (h : nearest a l<nearest a r) :
    ∃ z : ℕ, 2*(a:ℚ)*l < 2*(z:ℚ)+1 ∧ 2*(z:ℚ)+1 ≤ 2*(a:ℚ)*r := by
  unfold nearest at h
  refine ⟨⌊(a:ℚ)*l+1/2⌋₊,?_,?_⟩
  · linarith only [Nat.lt_floor_add_one ((a:ℚ)*l+1/2)]
  have hu : (↑⌊(a:ℚ)*l+1/2⌋₊:ℚ)+1≤↑⌊(a:ℚ)*r+1/2⌋₊ := by
    exact_mod_cast Nat.succ_le_of_lt h
  linarith only [hu,Nat.floor_le (by positivity : 0≤(a:ℚ)*r+1/2)]

lemma split_at (hl : 0≤l) (h₁ : 2*(a:ℚ)*l < 2*(j:ℚ)+1)
    (h₂ : 2*(j:ℚ)+1 ≤ 2*(a:ℚ)*r) :
    nearest a l<nearest a r := by
  unfold nearest
  have hu : ⌊(a:ℚ)*l+1/2⌋₊ < j+1 := by
    apply (Nat.floor_lt (by positivity)).mpr
    push_cast
    linarith only [h₁]
  have hv : j+1≤⌊(a:ℚ)*r+1/2⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith only [h₂]
  exact hu.trans_le hv

lemma odd_refinement (hl : 0≤l) (hlr : l≤r) (h : nearest a l<nearest a r)
    (ha : b=(2*m+1)*a) : nearest b l<nearest b r := by
  obtain ⟨j,h₁,h₂⟩ := line (hl.trans hlr) h
  rw [ha]
  apply split_at (j:=(2*m+1)*j+m) hl
  · push_cast
    linarith only [mul_lt_mul_of_pos_left h₁ (by positivity : (0:ℚ)<2*m+1)]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℚ)≤2*m+1)]

end Grid
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
