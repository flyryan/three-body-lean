module

public import ThreeBody.SpatialAnalyticSafetyRebase

/-! # Uniform ordinary launch dates inside continuous families of records -/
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


namespace Safety
open scoped ENNReal NNReal
variable {ρ : ℝ≥0} {C₀ ε : ℝ}
  {j : FormalMultilinearSeries ℝ ℝ ℝ} {R₀ : ℝ≥0∞}

/-- A collision shape with all coefficients specified. -/
def PhysicalAt (J : ℕ → ℝ) := ∃ (t : ℝ) (X : Trial t), X.hit ∧ Parameters.signal X=J

def CanStart (J : ℕ → ℝ) (s : ℝ) :=
  ∀ {t : ℝ} (X : Trial t), X.hit → Parameters.signal X=J →
    ∃ Y : Trial s, Y.mass=X.mass ∧ Dates.First Y ∧
      Y.energy=X.energy ∧ Y.spin=X.spin ∧
      total Y.mass Y.start Y.speed=total X.mass X.start X.speed ∧
      (X.life=univ → Y.life=univ) ∧ Parameters.signal Y=J

lemma value (X : Trial t) : Parameters.signal X 0=X.size t := by
  unfold Parameters.signal Sweep.readings
  rw [term_zero]
  simp [chart]

variable {Z : Type*} [TopologicalSpace Z] [BaireSpace Z] {W : Set Z}

/-- On some smaller open region every physical realization of each
record can be based at a common short distance from the collision.
No global existence or angular momentum assumption. -/
theorem common (J : Z → ℕ → ℝ) (ho : IsOpen W) (hne : W.Nonempty)
    (hc : ∀ n, ContinuousOn (fun x => J x n) W) (ha : ∀ x∈W, PhysicalAt (J x)) :
    ∃ U : Set Z, IsOpen U ∧ U.Nonempty ∧ U⊆W ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x∈U, CanStart (J x) s := by
  have hw (x) (hx : x∈W) : ∃ p : ℝ → ℝ, AnalyticAt ℝ p 0 ∧ J x=term p := by
    obtain ⟨t,X,_,he⟩ := ha x hx
    exact ⟨_,analytic_chart X.valid (regular_launch X.valid) X.inside,he.symm⟩
  obtain ⟨B,ho',hne',hs,ρ,C,hρ,hb⟩ := Window.common J ho hne hc hw
  obtain ⟨x,hx⟩ := hne'
  obtain ⟨t,X,_,he⟩ := ha x (hs hx)
  have h₀ : 0<J x 0 := by
    rw [←he,value]
    exact (X.valid.flight.laws _ X.inside).apart
  have hC : 0<C := h₀.trans_le (by simpa [Real.norm_eq_abs,abs_of_pos h₀] using hb x hx 0)
  let e := J x 0/2
  have hp : 0<e := by unfold e; positivity
  let U := B ∩ (fun y => J y 0) ⁻¹' Ioi e
  have hU : IsOpen U := (hc 0).mono hs |>.isOpen_inter_preimage ho' isOpen_Ioi
  refine ⟨U,hU,⟨x,hx,show e<J x 0 from half_lt_self h₀⟩,
    fun _ h => hs h.1,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (pow_pos (reach_lt hρ hC hp).1 3)] with s hu
  intro y hy t' Y hY hJ
  have hy' : e<J y 0 := hy.2
  have hv : e≤Y.size t' := by rw [←value,hJ]; exact hy'.le
  obtain ⟨Z,hm,hf,hE,hS,ht,hg,hz⟩ := first hY
    (by rw [hJ]; exact hb y hy.1) hρ hC hp hv hu.1 hu.2
  exact ⟨Z,hm,hf,hE,hS,ht,hg,hz.trans hJ⟩

end Safety
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
