module

public import ThreeBody.SpatialWeighedQuery

/-! # An open set of collision parameters for each type of prior information -/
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


namespace Weighed
open Sparse
variable {j : Data} {X Y Z : Trial t} {R' ℓ' : ℝ}
open MeasurementDimension
open Parameters (Sensor result query)
variable {r₀ : Prior} {m : ℕ} {F₀ : Sensor}
namespace Prior
variable {u₀ v₀ : Prior}

def Valid (r₀ : Prior) := ∀ s, r₀.spin=some s → 0≤s

abbrev Point (r₀ : Prior) := Fin r₀.rows.length → ℝ

lemma dim (r₀ : Prior) : Module.finrank ℝ r₀.Point=r₀.rows.length := by simp [Point]

def readX (u₀ : Prior) (x : u₀.Point) (k : ℕ) :=
  if h : k<u₀.rows.length then x ⟨k,h⟩ else 0

def size (M : Masses) (u₀ : Prior) (x : u₀.Point) := outerMass M*(u₀.readX x 0)^2

/-- Squared transverse speed in units of the distance to the pair.
It is a free coordinate unless angular momentum is given. -/
def speed (M : Masses) (u₀ : Prior) (x : u₀.Point) :=
  match u₀.spin with
  | none => u₀.readX x 4
  | some v => v/(u₀.size M x)^2

def lateral (u₀ : Prior) (x : u₀.Point) :=
  if u₀.spin=some 0 then 0 else u₀.readX x 3

def shape (M : Masses) (ℓ : ℝ) (u₀ : Prior) (x : u₀.Point) :=
  match u₀.energy with
  | none => u₀.readX x (u₀.rows.length-1)
  | some v => 9*(v+u₀.size M x*(M.G*M.total/(u₀.readX x 0)^3)-
      u₀.size M x*((u₀.readX x 1)^2+u₀.speed M x)/2)/(5*(innerMass M*ℓ^2))

def datum (M : Masses) (ℓ : ℝ) (u₀ : Prior) (x : u₀.Point) : Data :=
  let d := u₀.readX x 0
  let p := u₀.readX x 1
  let z := u₀.readX x 2
  ⟨u₀.size M x,innerMass M*ℓ^2,z,p,p*z+u₀.lateral x,p^2+u₀.speed M x,u₀.shape M ℓ x,
    M.G*M.total/d^3,M.G*M.m₁/d^3,(left M-right M)*(ℓ/d),left M*right M*(ℓ/d)^2⟩

def region (M : Masses) (u₀ : Prior) : Set u₀.Point :=
  {x | 0<u₀.readX x 0 ∧ (u₀.readX x 2)^2<1 ∧
    (u₀.spin=some 0 ∨ (u₀.lateral x)^2 < (1-(u₀.readX x 2)^2)*u₀.speed M x)}

variable {x₀ : u₀.Point}
lemma positive (hx : x₀ ∈ u₀.region M) : 0<u₀.size M x₀ :=
  mul_pos (outer_pos M) (pow_pos hx.1 _)

lemma transverse (hx : x₀ ∈ u₀.region M) :
    0≤u₀.speed M x₀ ∧ (u₀.lateral x₀)^2 ≤ (1-(u₀.readX x₀ 2)^2)*u₀.speed M x₀ := by
  rcases hx.2.2 with h|h
  · simp [lateral,h,speed]
  have he := lt_of_le_of_lt (sq_nonneg _) h
  exact ⟨(pos_of_mul_pos_right he (sub_pos.mpr hx.2.1).le).le,h.le⟩

theorem actual (hl : 0<ℓ) (hk : ℓ^3=9*gm M/2) (hx : x₀∈u₀.region M) :
    Possible (u₀.datum M ℓ x₀) ∧ ScaleFor (u₀.datum M ℓ x₀) M (u₀.readX x₀ 0) ℓ := by
  have hr : 0<u₀.readX x₀ 0 := hx.1
  have he := actual_balance M hl hr
  rw [Balanced,pressure_eq _ hl hr] at he
  obtain ⟨hs,ht⟩ := transverse hx
  refine ⟨⟨positive hx,mul_pos (inner_pos M) (pow_pos hl _),
    div_pos (mul_pos M.grav M.h₁) (pow_pos hr _),?_,he,restriction M _ hk,hx.2.1.le,
    le_add_of_nonneg_right hs,?_⟩,hr,hl,rfl,rfl,rfl,rfl,hk,rfl,rfl⟩
  · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
      (show M.m₁<M.total by rw [Masses.total]; linarith only [M.h₂,M.h₃]) M.grav) (pow_pos hr _)
  simpa only [datum,add_sub_cancel_left] using ht

end Prior
end Weighed
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
