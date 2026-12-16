module

public import ThreeBody.SpatialSplitFree

/-! # The exact uniform order for a changing squared cosine -/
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

namespace TurningRay
variable {r₀ : ℝ}

/-- Including the gravity, energy and slope in the specification does
not lower the uniform order needed when the angle is changing. -/
def Sufficient (G e r : ℝ) (n : ℕ) : Prop :=
  ∀ {t : ℝ} (x : Trial t), x.mass.G=G → x.hit → x.energy=e →
    deriv x.size t=2*r → x.angularTest≠0 → x.Identified n

theorem sharp (G e r : ℝ) (hG : 0<G) : Sufficient G e r n ↔ 17≤n := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨M,N,hg,_,hp⟩ := any_energy G e r hG (by norm_num : (1/10:ℝ)^2≤1/100)
      (by norm_num)
    obtain ⟨t,x,y,a,hx,_,he,hr,j⟩ := hp.exists
    exact j.split.two.2.2.2.1 (h x (by rw [hx,hg]) j.split.two.1 he hr j.angle.1 y
      (j.split.two.2.2.1.mono (by omega)))
  intro hn t x _ hx _ _ ha y hy
  exact Double.Trial.unique_sweep hx ha y (hy.mono hn)

/-- Competitors are tested on size alone. Only the observed collision
must pass the physical conditions. -/
def FreeSufficient (G : ℝ) (n : ℕ) : Prop :=
  ∀ {t : ℝ} (x : Trial t), x.mass.G=G → x.SignalTest → x.angularTest≠0 →
    ∀ y, x.agrees y n → x.same y

theorem sharp_free (G : ℝ) (hG : 0<G) : FreeSufficient G n ↔ 17≤n := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨M,N,hg,_,hp⟩ := graph_only G 1 hG one_ne_zero
      (by norm_num : (1/10:ℝ)^2≤1/100) (by norm_num)
    obtain ⟨t,x,y,hx,_,j,k,_⟩ := hp.exists
    exact k.2.2.2.1 (h x (by rw [hx,hg]) (j.signal one_ne_zero rfl).1 j.angle.1 y
      (k.2.2.1.mono (by omega)))
  intro hn t x _ hx ha y hy
  exact (Double.Trial.unique_sweep hx.1 ha).free (by decide) hx (hy.mono hn)

end TurningRay
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
