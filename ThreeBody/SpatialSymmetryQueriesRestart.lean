module

public import ThreeBody.SpatialSymmetryQueriesUnits

/-! # Preserving the named pair when moving the starting time and changing the units -/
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
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace SymmetryQueries
open OddTest
variable {j : Data} {X : Trial t} {m : ℕ} {l : ℝ}

lemma rebase (hx : At G X) (hs : 0<s)
    (ho : ∀ v ∈ Ico (t-s) t, Sundman.ordinary (X.path v)) :
    ∃ Y : Trial s, At G Y ∧ Parameters.signal Y=Parameters.signal X := by
  obtain ⟨⟨hg,hl,_,_,hp,_⟩,hh⟩ := hx
  have allmem (u : ℝ) : u∈X.life := by rw [hl]; exact mem_univ _
  have h₀ := ho (t-s) ⟨le_rfl,sub_lt_self _ hs⟩
  obtain ⟨D,g,H,_,_,_,hf⟩ := Fork.date X.valid.flight (allmem (t-s)) h₀
  have hall (u : ℝ) := hf u (allmem _)
  have hh' (v : ℝ) : g v=X.path (v+(t-s)) := (hall v).2
  have hspin : total X.mass (X.path (t-s)) (deriv X.path (t-s))=
      total X.mass X.start X.speed := by
    have hv := spin_invariant X.valid.flight X.valid.flight.origin (allmem (t-s))
      (regular_start X.valid) h₀
    rwa [X.valid.position,X.valid.velocity.deriv] at hv
  let Y : Trial s := ⟨X.mass,_,_,D,g,H,(hall s).1⟩
  have hc : lengthAt g s=0 := by
    rw [lengthAt,hh',show s+(t-s)=t by ring]
    exact hh
  have hv : Y.spin=X.spin := congrArg (fun x : E => ‖x‖^2) hspin
  refine ⟨Y,⟨⟨hg,eq_univ_of_forall fun u => (hall u).1,hs,
    Alternatives.collision hc,hv.symm ▸ hp,?_⟩,hc⟩,?_⟩
  · rintro v ⟨ha,hb⟩
    change Sundman.ordinary (g v)
    rw [hh']
    exact ho _ ⟨by linarith,by linarith⟩
  have heq : chart Y.size s = chart X.size t := by
    funext u
    change X.mass.spread (g (s+u^3)) = X.mass.spread (X.path (t+u^3))
    rw [hh',show s+u^3+(t-s)=t+u^3 by ring]
  exact congrArg term heq

lemma adjust (hl : 0<l) (hs : 0<s) (ht : l^3*s=t) (hx : At G X) :
    ∃ Y : Trial s, At G Y ∧ Parameters.signal Y=Similarity.change l (Parameters.signal X) := by
  obtain ⟨⟨hg,hd,_,_,hp,hb⟩,hc⟩ := hx
  have H := X.valid
  rw [hd] at H
  let Y : Trial s := ⟨X.mass,_,_,univ,_,Similarity.global hl H,mem_univ _⟩
  have he : Y.spin=(l⁻¹)^2*X.spin := by
    change spinSquare X.mass ((l^2)⁻¹ • X.start) (l • X.speed)=_ * spinSquare _ _ _
    rw [spinSquare,spinSquare,Similarity.vector hl,norm_smul,Real.norm_of_nonneg
      (inv_pos.mpr hl).le,mul_pow]
  have hc' := Dates.scaled_hit ht hc
  refine ⟨Y,⟨⟨hg,rfl,hs,Alternatives.collision hc',
    by rw [he]; exact mul_pos (by positivity) hp,?_⟩,hc'⟩,?_⟩
  · intro u hu
    change Sundman.ordinary (Similarity.motion l X.path u)
    rw [Similarity.motion,Scale.regular_iff (by positivity)]
    exact hb _ ⟨mul_nonneg (pow_pos hl _).le hu.1,
      (mul_lt_mul_of_pos_left hu.2 (pow_pos hl 3)).trans_eq ht⟩
  funext n
  exact Similarity.row (analytic_chart X.valid (regular_launch X.valid) X.inside) ht n

end SymmetryQueries
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
