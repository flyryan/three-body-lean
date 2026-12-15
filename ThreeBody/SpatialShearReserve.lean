module

public import ThreeBody.SpatialShearHalting

/-! # No computable lower-distance budget even at fixed energy and momenta -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shear
open Burrau
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (total angular_vector)
open BoundedPair (Tail Trial Outcome turn lengthAt clearance)
open Ejection (jacobi separation radialSpeed)
open Detection (innerRadius rho)
open RadialPhase (Leg lenz reaction response)
open LongRange (Contacts RepeatTest moment_scale moment_add moment_self)
open Average (area_right)
open Beyond (combined ratio outer)
variable {M : Masses} {Q V P Z : Triple3} {X Y : ℝ → E}
  {x y z u w K N : E} {D : Set ℝ} {f : ℝ → Triple3}
  {p q t s r T e v L a b c d j k S A B R σ : ℝ}

namespace Example
open Shooting.Tilt (mass base normal base_norm normal_norm weight gravity)
open Retune (Same shift shift_pair shift_outer)


namespace Program
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Enclosures (gap gap_pos read)
open LongRange (shocks)
variable {c₀ : Code} {n j : ℕ}

lemma lateral (hj : 1 ≤ j) (hk : j ≤ 2) (c : Code) :
    0 ≤ transverse j (Names.value c) ∧ transverse j (Names.value c) ≤ Names.value c := by
  have hn : 0 ≤ Names.value c := by
    rcases Names.dyadic c with he|⟨k,he⟩
    · exact he.ge
    · rw [he]; exact (gap_pos _).le
  have hu : (j:ℝ) ≤ 2 := by exact_mod_cast hk
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  unfold transverse
  refine ⟨by positivity, (div_le_self (by positivity) (by nlinarith)).trans ?_⟩
  exact mul_le_of_le_one_left hn (by linarith)

lemma small (hj : 1 ≤ j) (hk : j ≤ 2) (H : FlightAt j c₀ D f) (hT : 0 ≤ T) :
    ∃ t ∈ Ioo T (T+15), lengthAt f t ≤ Names.value c₀ := by
  have hf := fate H (window hj hk c₀).profile
  obtain ⟨hp,hh⟩ := lateral hj hk c₀
  rcases eq_or_ne (transverse j (Names.value c₀)) 0 with hz|hz
  · obtain ⟨t,ht,he⟩ := hf.exact hz T hT
    exact ⟨t,⟨ht.1,ht.2.trans (by linarith)⟩,he.le.trans (hp.trans hh)⟩
  obtain ⟨t,ht,hm⟩ := hf.every hz T hT
  have h := (hf.closest hz t (hT.trans ht.1.le) hm).2
  have hu := hh.trans ((le_abs_self _).trans (Names.bound c₀))
  exact ⟨t,ht,h.le.trans ((show 25006/100000 * transverse j (Names.value c₀)^2 ≤
    transverse j (Names.value c₀) by nlinarith only [hp,hu]).trans hh)⟩

/-- Even on collision-free inputs, a total predictor cannot always supply
an exponent for a positive floor, no matter how late that floor can start. -/
theorem no_budget (hj : 1 ≤ j) (hk : j ≤ 2) :
    ¬ ∃ b : Code → ℕ, Computable b ∧
      ∀ c, Free j c → ∃ D f, FlightAt j c D f ∧ ∃ T, ∀ t ≥ T, gap (b c) ≤ lengthAt f t := by
  rintro ⟨b,hb,h⟩
  apply Names.no_modulus
  refine ⟨fun c => b c + 1,Primrec.succ.to_comp.comp hb,fun c hc => ?_⟩
  obtain ⟨D,f,H,T,hT⟩ := h c ((reductions hj hk c).2.2.mpr hc)
  obtain ⟨t,ht,hs⟩ := small hj hk H (le_max_left 0 T)
  have hx := (hT t ((le_max_right _ _).trans ht.1.le)).trans hs
  apply lt_of_lt_of_le _ hx
  have hp := gap_pos (b c)
  unfold Enclosures.gap at hp ⊢
  rw [pow_succ]
  linarith

end Program

end Example

end Tidal.Shear

end ThreeBody.Space
