module

public import ThreeBody.SpatialShearPackets

/-! # Recovering the velocity vector and its certified precision -/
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

lemma formula (j k d : ℕ) (hd : 0 < d) :
    decode (j,2736*j*k*k,2736*j*k*d,1403569*(d*d+k*k)) = initial j (k/d) := by
  have hr : (0:ℝ) < d := by exact_mod_cast hd
  change _ = placed j (correction j (k/d))
  rw [placed_formula]
  have he : correction j (k/d) =
      (((2736*j*k*k:ℕ):ℝ)/(1403569*(d*d+k*k):ℕ)) • base +
      (((2736*j*k*d:ℕ):ℝ)/(1403569*(d*d+k*k):ℕ)) • normal := by
    rw [correction,ray,smul_add,smul_smul]
    congr 2 <;> unfold transverse <;> push_cast <;> field_simp
  rw [he]
  rfl

lemma decodes (j : ℕ) (c : Code) (n : ℕ) :
    decode (packet j c n) = initial j (read n (Names.mid c n)) := by
  have he : Enclosures.read n (Names.mid c n) =
      (Names.mid c n:ℝ)/((2^n:ℕ):ℝ) := by
    simp only [Enclosures.read,Enclosures.gap,Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat,
      one_mul,inv_pow,div_eq_mul_inv]
  rw [he]
  exact formula j (Names.mid c n) (2^n) (by positivity)

def start (j : ℕ) (c : Code) : Triple3 := initial j (Names.value c)

theorem accuracy (hj : 1 ≤ j) (hk : j ≤ 2) (c : Code) (n : ℕ) :
    Level j (start j c) ∧ Level j (decode (packet j c n)) ∧
      ‖start j c - decode (packet j c n)‖ ≤ gap n := by
  rw [decodes,start]
  refine ⟨match_level _ _,match_level _ _,(initial_le (by exact_mod_cast hj)
    (by exact_mod_cast hk) _ _).trans ?_⟩
  simpa only [Enclosures.Holds,Names.stream,Enclosures.read_one] using
    (Names.represents c).holds n

end Program

end Example

end Tidal.Shear

end ThreeBody.Space
