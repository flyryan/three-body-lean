module

public import ThreeBody.SpatialShearReserve

/-! # A one-integer test when a correct fraction is given explicitly -/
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

def predicts (a : Packet) : Bool := decide (a.2.2.1 = 0)

theorem explicit (a : Packet) (hd : 0 < a.2.2.2) (hj : 1 ≤ a.1) (hk : a.1 ≤ 2)
    (hv : Level a.1 (decode a)) (H : MaximalFlight mass lineUp (decode a) D f) :
    (predicts a = true ↔ (shocks f).Nonempty) ∧
    (predicts a = true ↔ (shocks f).Infinite) := by
  have hp : (1:ℝ) ≤ a.1 := by exact_mod_cast hj
  have hq : (a.1:ℝ) ≤ 2 := by exact_mod_cast hk
  have ht := classify hp hq hv H
  rw [ht.2.2,ht.2.1,and_self,←zero_iff hp hv]
  let x := ((a.2.1:ℝ)/a.2.2.2) • base + ((a.2.2.1:ℝ)/a.2.2.2) • normal
  have hv' : decode a = placed a.1 x := by rw [placed_formula]; rfl
  rw [hv',spin,vector_pair,placed_pair]
  dsimp only [x]
  rw [moment_add,area_right,area_right,moment_self,smul_zero,zero_add,
    norm_smul,moment_one,mul_one,Real.norm_eq_abs,abs_eq_zero,div_eq_zero_iff]
  simp [predicts,hd.ne']

/-- Knowing that all the limiting velocities are rational does not give
a uniform way to tell when the approximations have become exact. -/
theorem no_cutoff (hj : 1 ≤ j) (hk : j ≤ 2) :
    ¬ ∃ b : Code → ℕ, Computable b ∧
      ∀ c, decode (packet j c (b c)) = start j c := by
  rintro ⟨b,hb,h⟩
  have h₀ : Computable (fun c => packet j c (b c)) :=
    (primitive j).to_comp.comp Computable.id hb
  have h₁ : Computable (fun c => (packet j c (b c)).2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp h₀))
  have h₂ : ComputablePred (fun c => (packet j c (b c)).2.2.1 = 0) :=
    by
      have hp : PrimrecPred (fun k : ℕ => k = 0) := Primrec.eq.comp Primrec.id (Primrec.const 0)
      obtain ⟨d,h⟩ := hp.computablePred
      exact ⟨fun c => d _,h.comp h₁⟩
  apply ComputablePred.halting_problem_not_re 0
  apply h₂.to_re.of_eq
  intro c
  obtain ⟨D,f,H⟩ := exists_flight j c
  have hh : MaximalFlight mass lineUp (decode (packet j c (b c))) D f := by
    rw [h c]; exact H
  have hg := (explicit _ (positive c (b c) j) hj hk (accuracy hj hk c (b c)).2.1 hh).2
  exact (by simpa only [predicts,decide_eq_true_eq] using
    hg.trans (physical hj hk H).2.2.2.1)

end Program

end Example

end Tidal.Shear

end ThreeBody.Space
