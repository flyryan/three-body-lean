module

public import ThreeBody.SpatialShearModulus

/-! # A primitive recursive integer encoding of the launch velocities -/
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

/-- The first entry is the radial speed. The next two are the axial and
transverse numerators of the inner relative velocity. The last is their
common positive denominator. -/
abbrev Packet := ℕ × ℕ × ℕ × ℕ

def packet (j : ℕ) (c : Code) (n : ℕ) : Packet :=
  let k := Names.mid c n
  let d := 2^n
  (j, 2736*j*k*k, 2736*j*k*d, 1403569*(d*d+k*k))

def decode (a : Packet) : Triple3 :=
  let x := ((a.2.1:ℝ)/a.2.2.2) • base + ((a.2.2.1:ℝ)/a.2.2.2) • normal
  ((a.1:ℝ) • base + (-(1/2052):ℝ) • x,
    (-(2051/4104):ℝ) • x, (2053/4104:ℝ) • x)

lemma positive (c : Code) (n j : ℕ) : 0 < (packet j c n).2.2.2 := by
  simp only [packet]
  positivity

lemma binary : Primrec (fun n : ℕ => 2^n : ℕ → ℕ) := by
  let g (_ k : ℕ) := 2*k
  have hg : Primrec₂ g := Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd
  apply (Primrec.nat_rec₁ 1 hg).of_eq
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    change 2 * Nat.rec (motive:=fun _ => ℕ) 1 g n = 2^(n+1)
    rw [ih,pow_succ,mul_comm]

lemma primitive (j : ℕ) : Primrec₂ (packet j) := by
  have hk : Primrec (fun a : Code × ℕ => Names.mid a.1 a.2) := Names.primitive
  have hd : Primrec (fun a : Code × ℕ => (2:ℕ)^a.2) := binary.comp Primrec.snd
  have hc := Primrec.nat_mul.comp (Primrec.const (2736*j)) hk
  exact (Primrec.const j).pair ((Primrec.nat_mul.comp hc hk).pair
    ((Primrec.nat_mul.comp hc hd).pair
      (Primrec.nat_mul.comp (Primrec.const 1403569)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp hd hd)
          (Primrec.nat_mul.comp hk hk)))))

end Program

end Example

end Tidal.Shear

end ThreeBody.Space
