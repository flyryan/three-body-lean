module

public import ThreeBody.SpatialDoubleRecover

/-! # Testing a proposed full solution at one date without supplying the colliding pair -/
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
variable {x y d A B w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {l v z : ℝ}

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}


namespace Double

/-- Any regular launch and its maximal solution, defined at the date
of the measurement. No collision or escape assumption. -/
structure Trial (t : ℝ) where
  mass : Masses
  start : Triple3
  speed : Triple3
  life : Set ℝ
  path : ℝ → Triple3
  valid : MaximalFlight mass start speed life path
  inside : t∈life

namespace Trial

variable (x y : Trial t)

def size := inertiaAt x.mass x.path
def energy := x.mass.energyOf x.start x.speed
def spin := spinSquare x.mass x.start x.speed
def hit := ¬Sundman.ordinary (x.path t)
def same := SameOrbit x.mass y.mass x.start x.speed y.start y.speed x.life y.life x.path y.path
def agrees (n : ℕ) := Jet n x.size t y.size t

/-- This is the same physical candidate with the colliding pair moved
to the last two slots. -/
structure View (x : Trial t) where
  mass : Masses
  start : Triple3
  speed : Triple3
  path : ℝ → Triple3
  ray : E
  cycle : Cycled x.mass x.start x.speed x.path mass start speed path
  site : Sight mass (mass.energyOf start speed) x.life path t ray

lemma view (h : x.hit) : Nonempty x.View := by
  have hl {L : Masses} {Q W : Triple3} {g : ℝ → Triple3}
      (hr : Cycled x.mass x.start x.speed x.path L Q W g) (hc : lengthAt g t=0) :
      Nonempty x.View := by
    obtain ⟨w,k⟩ := (Site.mk (hr.maximal x.valid).flight x.inside hc).sight
    exact ⟨⟨L,Q,W,g,w,hr,k⟩⟩
  rcases (labels_split x.path t).mp h with hc|hc|hc
  · exact hl (Q:=x.start) (W:=x.speed) (Or.inl ⟨rfl,rfl,rfl,rfl⟩) hc
  · exact hl (Q:=labels x.start) (W:=labels x.speed)
      (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩)) hc
  exact hl (Q:=labels (labels x.start)) (W:=labels (labels x.speed))
    (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl⟩)) hc

variable {x y : Trial t} {z : Trial t}

lemma refl (x : Trial t) (n : ℕ) : x.agrees x n := fun _ _ => rfl

lemma agrees.trans (h : x.agrees y n) (k : y.agrees z n) : x.agrees z n :=
  fun i hi => (h i hi).trans (k i hi)

lemma agrees.symm (h : x.agrees y n) : y.agrees x n :=
  fun i hi => (h i hi).symm

lemma agrees.mono {m : ℕ} (h : x.agrees y n) (le : m≤n) : x.agrees y m :=
  Jet.mono h le

lemma agrees.hit (h : x.agrees y n) (hn : 4≤n) (hx : x.hit) : y.hit := by
  obtain ⟨j⟩ := x.view hx
  have hh := h.mono hn
  have hr : Renamed x.mass x.start x.speed x.path j.mass j.start j.speed j.path :=
    Or.inl j.cycle
  unfold agrees size at hh
  rw [hr.inertia] at hh
  exact hh.other_contact j.site.toSite (j.cycle.maximal x.valid) y.valid y.inside

end Trial
end Double

end ThreeBody.Space.Tidal.LongRange.Impact
