module

public import ThreeBody.SpatialAllRowsExtension
public import ThreeBody.SpatialSplitEqual

/-! # All coefficients for a global orbit identified by its size alone -/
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


open Program (input coefficient batch)
variable {J : ℕ → ℝ} {K : ℝ → ℝ → Prop}

namespace Example

/-- Unit masses, gravity 1/9, unit radius. The third body has both radial
and transverse velocity. The limiting pair energy is zero. -/
def system : Masses := ⟨1,1,1,1/9,one_pos,one_pos,one_pos,by norm_num⟩

def sample : Program.Input ℚ :=
  ⟨2/3,1/2,3/5,1,7/5,2,0,1/3,1/9,0,1/4⟩

def state := Program.decode sample

lemma possible : Possible state := by
  constructor <;> norm_num [state,Program.decode,sample]

lemma scale : ScaleFor state system 1 1 := by
  constructor <;>
    norm_num [state,Program.decode,sample,system,innerMass,outerMass,gm,Masses.total,left,right]

lemma certified (j : Launch state system 1 1 t Q V D f) :
    D=univ ∧ j.trial.energy=4/9 ∧ j.trial.spin=4/9 ∧
    (∀ m n : ℕ, n≤m → Sweep.readings j.trial.size t n=((batch sample m n:ℚ):ℝ)) ∧
    ∀ y, j.trial.agrees y 15 → j.trial.same y := by
  refine ⟨j.global ?_,?_,?_,?_,?_⟩
  · norm_num [state,Program.decode,sample]
  · rw [←j.data.signed]
    norm_num [energy,state,Program.decode,sample]
  · rw [←j.data.square]
    norm_num [spin,state,Program.decode,sample]
  · intro m n hn
    exact (Program.rational j.run.sight j.units.cube j.run.maximal j.run.ordinary j.state hn).symm
  have hx : j.trial.SignalTest := TurningRay.decisive j
    (by norm_num [state,Program.decode,sample]) (by norm_num [state,Program.decode,sample])
  have ha : j.trial.angularTest≠0 := by
    rw [j.data.tests.2]
    norm_num [state,Program.decode,sample]
  have hb : 0≤j.trial.secondTest := by
    rw [j.data.tests.1]
    norm_num [second,state,Program.decode,sample]
  exact fun _ hy => (Double.Trial.unique_high j.hit ha hb).free (by decide) hx hy

/-- At each sufficiently short first date there is one actual global
motion with the listed coefficients at every order. Its first fifteen
orders already exclude every other orbit using the size graph alone. -/
theorem exact_record :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ x : Trial t,
      x.mass=system ∧ x.life=univ ∧ 0<t ∧ x.hit ∧
      (∀ s∈Ico 0 t, Sundman.ordinary (x.path s)) ∧
      x.energy=4/9 ∧ x.spin=4/9 ∧
      (∀ m n : ℕ, n≤m → Sweep.readings x.size t n=((batch sample m n:ℚ):ℝ)) ∧
      ∀ y, x.agrees y 15 → x.same y := by
  filter_upwards [scale.launch possible] with t ht
  obtain ⟨Q,V,D,f,j⟩ := ht
  obtain ⟨hu,h⟩ := certified j
  exact ⟨j.trial,rfl,hu,j.run.positive,j.hit,fun _ hs => (j.run.before _ hs).2,h⟩

end Example

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
