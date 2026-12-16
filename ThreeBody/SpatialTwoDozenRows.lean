module

public import ThreeBody.SpatialTwoDozenVelocity

/-! # A single record for all eight sign choices at the named collision -/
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


namespace Many
open Weighed
variable {j : Data} {X Y : Trial t} {B H D₀ V₀ x₀ y₀ a₀ ε : ℝ}
variable {h₁ h₂ h₃ : Bool}

abbrev Signs := Bool × Bool × Bool
def empty : Prior := ⟨none,none⟩

namespace Units
variable (u₀ : Units M)

def shape (ε : ℝ) (b : Signs) :=
  u₀.cosine (u₀.bend ε b.1) b.2.1

def datum (ε T : ℝ) (b : Signs) : Data :=
  let a := u₀.bend ε b.1
  let z := u₀.shape ε b
  u₀.row a (u₀.speed a T) z (u₀.side a z T b.2.2)

structure Ready (u₀ : Units M) (ε T : ℝ) (b : Signs) : Prop where
  small : Interior (u₀.axisSq (u₀.bend ε b.1))
  large : u₀.InteriorSpeed (u₀.bend ε b.1) (u₀.shape ε b) T

lemma late_ready (b : Signs) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ T in atTop, Ready u₀ ε T b := by
  filter_upwards [u₀.window b.1] with ε hw
  have hz : Interior ((u₀.shape ε b)^2) := by
    rw [shape,cosine_sq u₀ (by linarith only [hw.1])]
    exact hw
  filter_upwards [u₀.late (u₀.bend ε b.1) hz] with T ht
  exact ⟨hw,ht⟩

lemma valid_scale (ε T : ℝ) (b : Signs) : ScaleFor (u₀.datum ε T b) M u₀.far u₀.near :=
  u₀.scale _ _ _ _

variable {u₀} {b : Signs}
namespace Ready
variable (h : Ready u₀ ε T b)
include h

lemma angle : 0<u₀.axisSq (u₀.bend ε b.1) := by linarith only [h.small.1]

lemma square : (u₀.shape ε b)^2=u₀.axisSq (u₀.bend ε b.1) :=
  u₀.cosine_sq h.angle _

lemma valid : Possible (u₀.datum ε T b) := by
  refine u₀.physical ?_ h.large.speed.le ?_ _
  · rw [h.square]
    linarith only [h.small.2]
  rw [u₀.side_sq h.large.side]
  exact h.large.gram.le

lemma spin : (u₀.datum ε T b).p^2 < (u₀.datum ε T b).V := by
  simpa only [datum,row,zero_pow (by decide : 2≠0)] using h.large.speed

lemma positive : 0<energy (u₀.datum ε T b) := by
  simpa [energy,datum,row] using h.large.energy

omit h in
lemma sixth : (u₀.datum ε T b).c6=T := by
  simp only [Data.c6,datum,row,speed]
  ring

lemma last : (u₀.datum ε T b).c16=0 :=
  u₀.sixteenth (u₀.side_sq h.large.side _)

lemma all (k : ℕ) (hk : k∈empty.rows) :
    (u₀.datum ε T b).coefficient k =
      if k=0 then 1 else if k=6 then T else if k=8 then ε^2/28 else 0 := by
  simp [empty,Prior.rows] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact mul_zero _
  · exact sixth
  · exact u₀.eighth _ _
  · exact u₀.tenth h.square _ _
  exact h.last

end Ready
end Units

end Many
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
