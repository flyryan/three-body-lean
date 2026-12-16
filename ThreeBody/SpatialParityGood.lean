module

public import ThreeBody.SpatialParityTable

/-! # Both energy choices have positive angular momentum -/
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

variable {y' : ℝ}

structure Good (u₀ : Units M) (i : Data) : Prop where
  possible : Possible i
  scale : ScaleFor i M u₀.far u₀.near
  tilt : i.p^2 < i.V
  energy : 0<Lift.energy i

lemma Good.turn_good (h : Good u₀ i) : Good u₀ (turn i) :=
  ⟨turn_possible h.possible,turned h.scale,by simpa [turn] using h.tilt,h.energy⟩

lemma Good.launch (h : Good u₀ i) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ X : Trial t, Realizes M i X := by
  filter_upwards [Resolution.at_scale h.possible h.scale] with t ht
  obtain ⟨P,V,D,f,j⟩ := ht
  refine ⟨j.trial,rfl,⟨j.run.positive,j.hit,j.run.before⟩,j.global h.tilt,?_,
    j.whole.signed.symm,funext j.whole.reads⟩
  rw [←j.whole.square,Lift.spin]
  exact mul_pos (pow_pos h.possible.size _) (sub_pos.mpr h.tilt)

lemma Ready.good (h : Ready u₀ ε z z' T y') : Good u₀ (row₁ u₀ ε z T) ∧
    Good u₀ (row₂ u₀ ε z T) ∧ Good u₀ (row₃ u₀ ε z' T y') := by
  have ha : 0^2≤(1-z^2)*u₀.speed (-ε) T := by
    rw [zero_pow (by decide : 2≠0)]
    exact mul_nonneg (by linarith only [h.high]) h.first.le
  have hb : (point u₀ (-ε) z 0 T ).p^2 < (point u₀ (-ε) z 0 T).V := by
    simpa [point,Units.row] using h.first
  refine ⟨⟨u₀.physical (by linarith only [h.high]) h.first.le ha _,u₀.scale _ _ _ _,hb,
    h.energy₁⟩,⟨u₀.physical ?_ h.first.le ?_ _,u₀.scale _ _ _ _,hb,h.energy₁⟩,
    ⟨u₀.physical ?_ h.second.le h.gram.le _,u₀.scale _ _ _ _,?_,h.energy₂⟩⟩
  · rw [neg_sq]
    linarith only [h.high]
  · rwa [neg_sq]
  · linarith only [h.bound]
  simpa [row₃,point,Units.row] using h.second

lemma Ready.diff (h : Ready u₀ ε z z' T y') (hm : M.m₂≠M.m₃) :
    (row₁ u₀ ε z T).c12≠(row₂ u₀ ε z T).c12 ∧
    (row₃ u₀ ε z' T y').c13≠(turn (row₃ u₀ ε z' T y')).c13 ∧
    energy (row₁ u₀ ε z T)≠energy (row₃ u₀ ε z' T y') := by
  refine ⟨?_,?_,?_⟩
  · intro he
    have hv := u₀.angle_unique hm (neg_sq z).symm (by linarith only [h.high]) he
    linarith only [hv,h.left]
  · intro he
    have hm : (row₃ u₀ ε z' T y').c13=(row₃ u₀ ε z' T (-y')).c13 := by
      simpa only [row₃,turn,point,Units.row,neg_zero] using he
    have hv := u₀.projection_unique (pow_pos h.right 2) hm
    linarith only [hv,h.nonzero]
  intro he
  linarith only [u₀.determine he,h.small]

end Parity
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
