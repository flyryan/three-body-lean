module

public import ThreeBody.SpatialShearDecode

/-! # The approximation sequence changes value at most once -/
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

/-- Every packet is the original radial launch or the exact final value.
The second alternative holds eventually, even for the radial launch. -/
theorem settles (j : ℕ) (c : Code) :
    (∀ n, decode (packet j c n) = coast j ∨ decode (packet j c n) = start j c) ∧
    (∀ᶠ n in atTop, decode (packet j c n) = start j c) := by
  classical
  simp only [decodes,start]
  by_cases h : Names.Seen c
  · have he : ∀ i < Nat.find h, ¬ Names.Stops c i := fun _ hi => Nat.find_min h hi
    have hn (n : ℕ) (hn : Nat.find h < n) :
        Enclosures.read n (Names.mid c n) = Names.value c := by
      rw [Names.after (Nat.find_spec h) he hn,Names.value,dite_eq_left h]
    constructor
    · intro n
      rcases lt_or_ge (Nat.find h) n with hl|hl
      · exact .inr (congrArg _ (hn n hl))
      left
      rw [Names.before (fun i hi => he i (hi.trans_le hl))]
      simpa [Enclosures.read] using initial_zero j
    filter_upwards [eventually_gt_atTop (Nat.find h)] with n ht
    rw [hn n ht]
  have hz := Names.zero_iff.mpr (mt Names.seen_iff.mpr h)
  have h₀ (n : ℕ) : Enclosures.read n (Names.mid c n) = 0 := by
    rw [Names.before (fun i _ hi => h ⟨i,hi⟩)]
    simp [Enclosures.read]
  simp only [hz,h₀,initial_zero,or_self,implies_true,Filter.eventually_true, and_self]

theorem rational (j : ℕ) (c : Code) :
    ∃ u : Packet, 0 < u.2.2.2 ∧ start j c = decode u := by
  obtain ⟨n,h⟩ := (settles j c).2.exists
  exact ⟨packet j c n,positive c n j,h.symm⟩

lemma window (hj : 1 ≤ j) (hk : j ≤ 2) (c : Code) : Window j (Names.value c) := by
  refine ⟨by exact_mod_cast hj,?_⟩
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have h : (j:ℝ) ≤ 2 := by exact_mod_cast hk
  exact (mul_le_mul h (Names.bound c) (abs_nonneg _) (by norm_num)).trans (by norm_num)

end Program

end Example

end Tidal.Shear

end ThreeBody.Space
