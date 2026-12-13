module

public import ThreeBody.SpatialLongPrefix
public import ThreeBody.SpatialGlobalClosest
public import ThreeBody.SpatialTwentySeven

/-! # Locating the ninth encounter and checking the two cutoffs -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Extended
open Enclosures.TestFlight (problem)

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

theorem prefix12 : Initial Nominal.list thirteen 12 (by decide) := by decide +kernel

theorem prefix24 : Initial thirteen twentySeven 24 (by decide) := by decide +kernel

theorem ninth24 : Wins thirteen ⟨8, by decide⟩ := by decide +kernel

theorem ninth49 : Wins twentySeven ⟨8, by decide⟩ := by decide +kernel

theorem ninth_pair : (thirteen.get (8 : Fin 13)).label = .bc := rfl

/-- Explicit bounds for the same ninth encounter in both forecasts. -/
theorem ninth_bounds {F : ℝ → Triple3} {t : ℝ}
    (hr : (thirteen.get (8 : Fin 13)).Contains F t) :
    t ∈ Ioo (15.82994050012322955:ℝ) 15.82994050012322956 ∧
    distance F .bc t ∈ Ioo (0.00041479452487450357:ℝ) 0.00041479452487450358 := by
  have h : (Nominal.entry .bc 158299405001232295562388778101308068
    414794524874503575084075187417).Contains F t := hr
  simp only [Report.Contains,Nominal.entry] at h
  push_cast at h
  exact ⟨Ioo_subset_Ioo (by norm_num) (by norm_num) h.1,
    Ioo_subset_Ioo (by norm_num) (by norm_num) h.2⟩

end Newton.Extended

end ThreeBody.Space
