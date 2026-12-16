module

public import ThreeBody.SpatialSplitOpposed
public import ThreeBody.SpaceFlyoutCoulombImpactEnergyThreshold

/-! # The exact order in the upper angular range -/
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


namespace Crossing

/-- Every prescribed unequal colliding pair gives a lower example.
The third mass may have any positive value. -/
theorem two (hd : M.m₂≠M.m₃) (hl : 0<ℓ) (hk : ℓ^3=9*gm M/2) (r a : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ x y : Trial t, Opposed x y M r a ∧
      x.energy=5*(innerMass M*ℓ^2)*a/9+outerMass M*(r^2+1)/2-outerMass M*(M.G*M.total) := by
  have hp : Possible (plus M ℓ r a) := possible M hl hk r a sq (by norm_num)
  have hm : Possible (minus M ℓ r a) := possible M hl hk r a (by rw [neg_sq,sq]) (by norm_num)
  have h₁ : ScaleFor (plus M ℓ r a) M 1 ℓ := unit_scale M hl hk _ _ _ _ _
  have h₂ : ScaleFor (minus M ℓ r a) M 1 ℓ := unit_scale M hl hk _ _ _ _ _
  filter_upwards [h₁.launch hp,h₂.launch hm] with t ht kt
  obtain ⟨P,V,D,f,j⟩ := ht
  obtain ⟨Q,W,F,g,l⟩ := kt
  exact ⟨j.trial,l.trial,compare hd j l,j.data.signed.symm⟩

theorem any_energy (hd : M.m₂≠M.m₃) (e r : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ (x y : Trial t) (a : ℝ), Opposed x y M r a ∧ x.energy=e := by
  obtain ⟨ℓ,hl,hk⟩ := positive_cube (show 0<9*gm M/2 by have := gm_pos M; positivity)
  let a := 9*(e-outerMass M*(r^2+1)/2+outerMass M*(M.G*M.total))/(5*(innerMass M*ℓ^2))
  filter_upwards [two hd hl hk r a] with t ht
  obtain ⟨x,y,h,he⟩ := ht
  refine ⟨x,y,a,h,?_⟩
  rw [he]
  have hm := inner_pos M
  unfold a
  field_simp
  ring

lemma Active.unique {x : Trial t} (hx : Active x) : x.Identified 15 :=
  Double.Trial.unique_high hx.1 hx.2.2 hx.2.1.le

def Sufficient (M : Masses) (e r : ℝ) (n : ℕ) :=
  ∀ {t : ℝ} (x : Trial t), x.mass=M → Active x → x.energy=e →
    deriv x.size t=2*outerMass M*r → x.Identified n

theorem sharp (hd : M.m₂≠M.m₃) (e r : ℝ) :
    Sufficient M e r n ↔ 15≤n := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨t,x,y,_,j,he⟩ := (any_energy hd e r).exists
    exact j.separate ((h x j.masses.1 j.first he j.slope y
      (j.match14.mono (by omega))).all_orders _)
  intro hn t x _ hx _ _ y hy
  exact hx.unique y (hy.mono hn)

def FreeSufficient (M : Masses) (n : ℕ) :=
  ∀ {t : ℝ} (x : Trial t), x.mass=M → x.SignalTest → Active x →
    ∀ y, x.agrees y n → x.same y

theorem sharp_free (hd : M.m₂≠M.m₃) :
    FreeSufficient M n ↔ 15≤n := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨ℓ,hl,hk⟩ := positive_cube (show 0<9*gm M/2 by have := gm_pos M; positivity)
    obtain ⟨t,x,y,j,_⟩ := (two hd hl hk 1 0).exists
    exact j.separate ((h x j.masses.1 (j.signal one_ne_zero rfl).1 j.first y
      (j.match14.1.mono (by omega))).all_orders _)
  intro hn t x _ hs hx y hy
  exact hx.unique.free (by decide) hs (hy.mono hn)

end Crossing
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
