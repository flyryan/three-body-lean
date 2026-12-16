module

public import ThreeBody.SpatialSweepTwins
public import ThreeBody.SpaceFlyoutCoulombImpactRowPhysical

/-! # An explicit test using just six measured coefficients and two totals -/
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
variable {v z : ℝ}

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}


namespace Sweep
open ContactSeries

/-- All observable quantities are Taylor coefficients in the clock
`t + u^3`. The two conserved inputs are energy and squared angular momentum. -/
def readings (p : ℝ → ℝ) (t : ℝ) := term (chart p t)

def radial (J : ℕ → ℝ) := J 3/(2*J 0)

def kinetic (J : ℕ → ℝ) (s : ℝ) := ((J 3/2)^2+s)/(2*J 0)

def signed (J : ℕ → ℝ) (e s : ℝ) := 9/(4*J 4)*(J 6-e-kinetic J s)

def moment (J : ℕ → ℝ) (a : ℝ) := 35/4*(J 10/J 4+a^3/63)

def change (J : ℕ → ℝ) (a : ℝ) :=
  (radial J*moment J a+91*J 13/(18*J 4))/2

variable {J : ℕ → ℝ} {I Λ z p y V₀ a g h w r : ℝ}

/-- The sign and the angular-motion test need only six coefficients. -/
theorem scan (hr : Readout J I Λ z p y V₀ a g h w r)
    (hi : 0 < I) (hc : 0 < Λ) (he : e=5*Λ*a/9+I*V₀/2-I*g)
    (hs : s=I^2*V₀-(I*p)^2) :
    signed J e s=a ∧ moment J (signed J e s)=ContactSeries.second h z ∧
    change J (signed J e s)=h*z*(y-p*z) := by
  have hk : kinetic J s=I*V₀/2 := by
    rw [kinetic,hr.row3,hr.row0,hs]
    field_simp
    ring
  have ha : signed J e s=a := by
    rw [signed,hk,hr.row4,hr.row6,he]
    field_simp
    ring
  have hm : moment J a=ContactSeries.second h z := by
    rw [moment,hr.row10,hr.row4]
    field_simp
    ring
  refine ⟨ha,by rw [ha,hm],?_⟩
  rw [ha,change,hm,hr.row13,hr.row4,radial,hr.row3,hr.row0,ContactSeries.second]
  field_simp
  ring

end Sweep

end ThreeBody.Space.Tidal.LongRange.Impact
