module

public import ThreeBody.SpatialParityPattern

/-! # One common first collision date with positive energy and angular momentum -/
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


namespace Parity
open Weighed
open Many (Units Realizes empty)
variable {X Y : Trial t} {j : Data} {m : ℕ} {K T₀ ε ρ z' y₀ : ℝ} {u₀ : Units M}

variable {Z W : Trial t} {y' : ℝ}

structure Case (M : Masses) (X : Trial t) : Prop where
  mass : X.mass=M
  eligible : Similarity.Eligible M.G X
  energy : 0<X.energy

lemma data (hu : Good u₀ i) (h : Realizes M i X) : Case M X :=
  ⟨h.system,⟨by rw [h.system],h.global,h.first.1,h.first.2.1,h.spin,
    fun _ hs => (h.first.2.2 _ hs).2⟩,by rw [h.energy];exact hu.energy⟩

lemma Case.adjust (h : Case M X) (hl : 0<ℓ) (hs : 0<s) (he : ℓ^3*s=t) :
    ∃ Y : Trial s, Case M Y ∧ Y.energy=ℓ^2*X.energy ∧
      Parameters.signal Y=Similarity.change ℓ (Parameters.signal X) := by
  obtain ⟨Y,he,hm,hg,_,hw⟩ := Similarity.adjust hl hs he h.eligible
  exact ⟨Y,⟨hm.trans h.mass,he,by rw [hg]; exact mul_pos (pow_pos hl _) h.energy⟩,hg,hw⟩

lemma Case.rotate (h : Case M X) : Case (masses M) (Dates.rotate X) := by
  have hp := congrArg masses h.mass
  refine ⟨hp,⟨?_,h.eligible.2.1,h.eligible.2.2.1,?_,?_,?_⟩,?_⟩
  · exact congrArg Masses.G hp
  · exact fun he => h.eligible.2.2.2.1 ((Ejection.Cycle.ordinary _).mp he)
  · change 0<spinSquare (masses X.mass) (labels X.start) (labels X.speed)
    rw [spin_cycle]
    exact h.eligible.2.2.2.2.1
  · exact fun _ hu => (Ejection.Cycle.ordinary _).mpr (h.eligible.2.2.2.2.2 _ hu)
  change 0<(masses X.mass).energyOf (labels X.start) (labels X.speed)
  rw [Ejection.Cycle.energy]
  exact h.energy

structure Quartet (M : Masses) (X Y Z W : Trial t) : Prop where
  a : Case M X
  b : Case M Y
  c : Case M Z
  d : Case M W
  first : X.energy=Y.energy
  second : Z.energy=W.energy
  different : X.energy≠Z.energy
  test : Pattern (Parameters.signal X) (Parameters.signal Y) (Parameters.signal Z)
    (Parameters.signal W)

theorem Ready.trials (h : Ready u₀ ε z z' T y') (hm : M.m₂≠M.m₃) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ X Y Z W : Trial t, Quartet M X Y Z W := by
  obtain ⟨ha,hb,hc⟩ := h.good
  filter_upwards [ha.launch,hb.launch,hc.launch,hc.turn_good.launch] with t a b c d
  obtain ⟨X,hx⟩ := a
  obtain ⟨Y,hy⟩ := b
  obtain ⟨Z,hz⟩ := c
  obtain ⟨W,hw⟩ := d
  refine ⟨X,Y,Z,W,data ha hx,data hb hy,data hc hz,data hc.turn_good hw,?_,?_,?_,?_⟩
  · rw [hx.energy,hy.energy]
    rfl
  · rw [hz.energy,hw.energy]
    rfl
  · rw [hx.energy,hz.energy]
    exact (h.diff hm).2.2
  rw [hx.record,hy.record,hz.record,hw.record]
  exact h.pattern hm

end Parity
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
