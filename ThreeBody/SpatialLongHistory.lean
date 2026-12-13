module

public import ThreeBody.SpatialLongResult
public import ThreeBody.SpatialLongNumbers
public import ThreeBody.SpatialNominalAgreement

/-! # Seven and thirteen earlier minima and the same closest event -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Extended
open Enclosures.TestFlight (problem)

variable {F : ℝ → Triple3} {b : Box} {plan : Survey} {eQ eV : ℚ}

/-- What either longer calculation establishes about the first two
time windows and the closest event on the entire run. -/
structure History (F : ℝ → Triple3) (e : ℝ) : Prop where
  first : (Turns F 0 12).ncard = 7
  second : (Turns F 0 24).ncard = 13
  predictions : ∃ σ, Nominal.Agreement F σ
  ninth : ∃ τ : Fin 13 → ℝ, Enumeration F 0 24 thirteen τ ∧
    ClosestOn F 0 e .bc (τ 8) ∧
    τ 8 ∈ Ioo (15.82994050012322955:ℝ) 15.82994050012322956 ∧
    distance F .bc (τ 8) ∈ Ioo (0.00041479452487450357:ℝ) 0.00041479452487450358

theorem history {τ : Fin 13 → ℝ} {e : ℝ}
    (he : Enumeration F 0 24 thirteen τ) (hc : ClosestOn F 0 e .bc (τ 8)) :
    History F e := by
  have h₀ := before he (by norm_num : ((12:ℚ):ℝ) ≤ 24) prefix12
  push_cast at h₀
  exact ⟨turns_card h₀,turns_card he,⟨_,Nominal.matching h₀⟩,
    τ,he,hc,ninth_bounds (he.bounds (8 : Fin 13))⟩

theorem history24 (hr : Result time24 eQ eV F b) : History F 24 := by
  obtain ⟨τ,he,hc⟩ := hr.history
  change Episodes F 0 ((24:ℚ):ℝ) thirteen τ at he
  have hh : ClosestOn F 0 ((24:ℚ):ℝ) .bc (τ (8 : Fin 13)) := hc _ ninth24
  push_cast at he hh
  exact history he.toEnumeration hh

theorem history49 (hr : Result time49 eQ eV F b) : History F 49 := by
  obtain ⟨τ,he,hc⟩ := hr.history
  change Episodes F 0 ((49:ℚ):ℝ) twentySeven τ at he
  have hh : ClosestOn F 0 ((49:ℚ):ℝ) .bc (τ (8 : Fin 27)) := hc _ ninth49
  have h₀ := before he.toEnumeration (by norm_num : ((24:ℚ):ℝ) ≤ ((49:ℚ):ℝ)) prefix24
  push_cast at h₀ hh
  exact history h₀ hh

end Newton.Extended

end ThreeBody.Space
