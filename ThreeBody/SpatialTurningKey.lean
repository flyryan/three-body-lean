module

public import ThreeBody.SpatialTurningRead

/-! # From the measured coefficients to a finite polynomial list -/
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

open Turning
namespace Counts

variable {J : Coeff} {j : Data} {X Y Z : Trial t}

def Key (J : Coeff) (a g h : ℝ) : Prop :=
  Candidate (J 4/J 0) (Sweep.moment J a) (intercept J a) (gradient J a)
    (base J a) (tilt J a) g h

open Turning.Shape
lemma reduce_three (h w z : ℝ) :
    w^2 * oct (second h z) h = 27*h*(third h w z)^2 := by
  unfold oct second third
  ring

lemma reduce_four (h w r z : ℝ) :
    (w^2+r) * quad (second h z) h = 9*h*fourth h w r z := by
  unfold quad second fourth
  ring

/-- The measured combinations obey both polynomial constraints even
at a zero of any of the angular factors or at equal inner masses. -/
theorem Reads.candidate (h : Reads J i) : Key J i.a i.g i.h := by
  let u := i.g*(i.w^2+4*i.r)
  have hₗ : J 4/J 0*i.h=i.g*i.r := by
    have hs := h.possible.size
    rw [h.cusp,h.size,div_mul_eq_mul_div,div_eq_iff hs.ne']
    linear_combination -h.possible.balance
  refine ⟨h.possible.single,h.possible.apart,u,?_,?_,?_⟩
  · unfold u; linear_combination i.g^3*h.possible.gravity
  · rw [h.moment,Shape.U,h.oct]
    unfold u
    linear_combination (-4*Shape.oct (second i.h i.z) i.h)*hₗ +
      i.g*reduce_three i.h i.w i.z
  rw [h.moment,Shape.V,h.quad]
  unfold u
  linear_combination (-3*Shape.quad (second i.h i.z) i.h)*hₗ +
    i.g*reduce_four i.h i.w i.r i.z

def signatureOf (i : Data) : ℝ × ℝ × ℝ := (i.a,i.g,i.h)

def Admitted (J : Coeff) (b : ℝ × ℝ × ℝ) :=
  ∃ i, Reads J i ∧ signatureOf i=b

lemma known {J : Coeff} (hp : ∃ i, Reads J i) : J 4/J 0≠0 := by
  obtain ⟨k,hk⟩ := hp
  rw [hk.cusp,hk.size]
  exact (div_pos hk.possible.cusp hk.possible.size).ne'

lemma at_most_sixty (hl : J 4/J 0≠0) (a : ℝ) :
    Limits (fun b : ℝ × ℝ × ℝ => b.1=a ∧ Key J a b.2.1 b.2.2) 60 := by
  refine (Turning.strengths hl (Sweep.moment J a) (intercept J a) (gradient J a)
    (base J a) (tilt J a)).fold le_rfl (fun b => (a,b)) ?_
  rintro ⟨x,y⟩ ⟨rfl,hy⟩
  exact ⟨y,hy,rfl⟩

end Counts
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
