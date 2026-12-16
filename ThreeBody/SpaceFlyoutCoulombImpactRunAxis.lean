module

public import ThreeBody.SpaceFlyoutCoulombImpactRunInput

/-! # Two signed gaps while the three bodies remain in their initial order -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
open Shooting.Inclined (total angular_vector vector_eq)
open Drifting (outerSpin)
open Ejection.Cycle (labels masses)
open Inertia (Listed marker)
variable {N₁ N₂ : Masses} {h₀ a₁ a₂ δ₁ δ₂ : ℝ}
namespace Shuttle
open Ejection.Line (pt Inline)
open Horizon.PositiveTime (signedRate guard guard_safe)
variable {κ₀ σ₀ : ℝ} {u₁ u₂ v₁ v₂ : ℝ → ℝ}
def ab (P : Triple3) := P.2.1 0 - P.1 0
def bc (P : Triple3) := P.2.2 0 - P.2.1 0
def lin (a b : ℝ) (P : Triple3) := a*ab P + b*bc P
def ok (P : Triple3) := 0 < ab P ∧ 0 < bc P
def test (P : Triple3) := min (ab P) (bc P)

lemma test_ok : 0 < test P ↔ ok P := lt_min_iff
lemma ok_start : ok start := by norm_num [ok,start,ab,bc]
lemma lin_start : lin a b start = 2*a+b := by norm_num [lin,ab,bc,start]; ring
lemma lin_kick : lin a b (kick s) = 100*s*(a-b) := by norm_num [lin,ab,bc,kick]; ring

lemma distances (h : Inline P) :
    P.2.1-P.1=pt (ab P) ∧ P.2.2-P.2.1=pt (bc P) ∧
    P.2.2-P.1=pt (ab P+bc P) := by
  have a := Ejection.Line.on_axis (show Ejection.Line.flip P.1=P.1 from congrArg Prod.fst h)
  have b := Ejection.Line.on_axis
    (show Ejection.Line.flip P.2.1=P.2.1 from congrArg (fun p => p.2.1) h)
  have c := Ejection.Line.on_axis
    (show Ejection.Line.flip P.2.2=P.2.2 from congrArg (fun p => p.2.2) h)
  unfold ab bc
  rw [a,b,c]
  simp [show P.2.1 0-P.1 0+(P.2.2 0-P.2.1 0)=P.2.2 0-P.1 0 by ring]

lemma regular (h : ok P) : Sundman.ordinary P := by
  rw [ordinary_edges]
  obtain ⟨ha,hb⟩ := h
  unfold ab at ha
  unfold bc at hb
  exact ⟨sub_ne_zero.mpr fun hh => by rw [hh] at ha; linarith,
    sub_ne_zero.mpr fun hh => by rw [hh] at hb; linarith,
    sub_ne_zero.mpr fun hh => by rw [hh] at ha; linarith⟩

lemma projection {g : ℝ → E} {x : E} (h : HasDerivAt g x t) :
    HasDerivAt (fun s => g s 0) (x 0) t :=
  (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 0).hasFDerivAt.comp_hasDerivAt t h

lemma derivative (a b : ℝ) (h : HasDerivAt f Q t) :
    HasDerivAt (fun u => lin a b (f u)) (lin a b Q) t :=
  (((projection h.snd.fst).sub (projection h.fst)).const_mul a).add
    (((projection h.snd.snd).sub (projection h.snd.fst)).const_mul b)

lemma continuous_ab : Continuous ab := by unfold ab; fun_prop
lemma continuous_bc : Continuous bc := by unfold bc; fun_prop
lemma continuous_lin (a b : ℝ) : Continuous (lin a b) :=
  (continuous_const.mul continuous_ab).add (continuous_const.mul continuous_bc)
lemma continuous_test : Continuous test := continuous_ab.min continuous_bc

end Shuttle

end Impact

end Tidal.LongRange

end ThreeBody.Space
