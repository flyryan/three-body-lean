module

public import ThreeBody.SpatialSignalIdentified
public import ThreeBody.SpatialSideExact

/-! # Comparing scaled data by field operations -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open Sides
open scoped RealInnerProductSpace
namespace QuotientTest

/-- No norms or square roots occur in the actual comparison. -/
structure Values (K : Type) where
  weights : ThreeValues K
  gravity : K
  record : Readout K

def matchAt {K : Type} [Field K] (x y : Values K) : Prop :=
  let z := y.weights.1 / x.weights.1
  y.weights.2.1 = z * x.weights.2.1 ∧
  y.weights.2.2 = z * x.weights.2.2 ∧
  x.gravity^2 = y.gravity^2*z^5 ∧
  x.record = Readout.map (fun u => z*u) y.record

def values (M : Masses) (P V : Triple3) : Values ℝ :=
  ⟨(M.m₁,M.m₂,M.m₃),M.G,input P V⟩

theorem input_iff : input P V = input Q W ↔ Equivalent P V Q W := by
  rw [Congruence.criterion]
  simp only [input,Readout.mk.injEq,Prod.mk.injEq,rows,data]
  tauto

theorem input_scale (s : ℝ) (P V : Triple3) :
    input (s • P) (s • V) = Readout.map (fun a => s^2*a) (input P V) := by
  simp only [input,skew,Readout.map,ThreeValues.map,Sides.a,Sides.b,Sides.c,
    Prod.smul_fst,Prod.smul_snd,←smul_sub,real_inner_smul_left,real_inner_smul_right,
    pow_two,mul_assoc,mul_sub]

lemma of_scale (hs : Scale s N M) (he : Equivalent P V (s • Q) (s • W)) :
    matchAt (values M P V) (values N Q W) := by
  have hp := hs.pos
  have hz : N.m₁/M.m₁=s^2 := by
    rw [hs.one]
    have hn := N.h₁
    field_simp
  rw [←input_iff,input_scale] at he
  simp only [matchAt,values,hz,hs.two,hs.three,hs.grav,he]
  refine ⟨?_,?_,?_,trivial⟩
  · field_simp
  · field_simp
  ring

end QuotientTest

end ThreeBody.Space.Tidal.LongRange.Impact
