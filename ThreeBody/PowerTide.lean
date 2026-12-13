module

public import ThreeBody.PowerEnergy

/-! # Third-order variation of the inner gravitational force -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Power

/-- Only interior force values enter this estimate. -/
def Tidal (P : Track) (s lam δ : ℝ) : Prop :=
  ∀ t ∈ Ioo 0 P.T,
    |(s - P.f t) / P.ε ^ 3 - 2 * lam * P.a t ^ 3| ≤ δ * P.a t ^ 3

lemma Tidal.mono {P : Track} {s lam δ η : ℝ} (h : Tidal P s lam δ)
    (hp : Law P) (le : δ ≤ η) : Tidal P s lam η :=
  fun t ht => (h t ht).trans
    (mul_le_mul_of_nonneg_right le (pow_pos (hp.gap t (Ioo_subset_Icc_self ht)) _).le)

end ThreeBody.Release.Power
