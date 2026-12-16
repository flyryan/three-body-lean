module

public import ThreeBody.SpaceRarityPairOpposite
public import ThreeBody.SpaceRarityJoinContact

/-! # The optimal lighter share has exact algebraic degree 802 -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical
open IntermediateField Module

set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

variable {r q x : ℝ}

theorem imbalance (hr : Place.Strip.Contains lower upper denom r)
    (he : Place.Strip.evaluate r P=0) (h : Optimal q x) :
    (deltaSq (AdjoinSimple.gen ℚ r) : ℝ) = (1-2*x)^2 := by
  have a := stationary hr he
  have hk := a.site.region.strip.curve
  have hj := Arc.share_square hk
  rw [←(a.optimum h).2] at hj
  have eq : (1-2*x)^2 = (4*(coord V r / coord U r)-3)⁻¹ := by
    rw [← one_div, eq_div_iff (by linarith only [hk])]
    exact hj
  rw [eq,coord,coord,div_div_div_cancel_right₀ (locate hr).1.ne']
  change ℚ⟮r⟯.val (deltaSq (AdjoinSimple.gen ℚ r)) = deltaSq r
  rw [send_delta]
  rfl

theorem split_geometry (h : Optimal q x) :
    ℚ⟮(1-2*x)^2⟯ = ℚ⟮11/q⟯ ∧ ℚ⟮11/q⟯ ≤ ℚ⟮x⟯ ∧ finrank ℚ ℚ⟮x⟯=802 := by
  obtain ⟨r,hr,he⟩ := root
  obtain ⟨σ,hs⟩ := opposite he
  obtain ⟨ha,hm⟩ := root_degree he
  have : FiniteDimensional ℚ ℚ⟮r⟯ := adjoin.finiteDimensional ha.isIntegral
  have hw : finrank ℚ ℚ⟮r⟯ = 401 := (adjoin.finrank ha.isIntegral).trans hm
  have hp : Nat.Prime (finrank ℚ ℚ⟮r⟯) := by rw [hw]; decide
  have hy := imbalance hr he h
  have hd := tower_degree hp hy hs
  rw [shift_simple, hw] at hd
  rw [identified hr he h]
  exact ⟨generates hp hy hs, hd.1, hd.2⟩

theorem split_degree (h : Optimal q x) :
    IsAlgebraic ℚ x ∧ (minpoly ℚ x).natDegree = 802 :=
  from_rank (by decide : 0 < 802) (split_geometry h).2.2

theorem from_split (h : Optimal q x) {K : IntermediateField ℚ ℝ} (hx : x ∈ K) :
    11/q ∈ K :=
  adjoin_simple_le_iff.mp ((split_geometry h).2.1.trans (adjoin_simple_le_iff.mpr hx))

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
