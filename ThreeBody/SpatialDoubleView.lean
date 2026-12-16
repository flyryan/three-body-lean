module

public import ThreeBody.SpatialDoubleTrial

/-! # Passing the measurement and its two possible energy values to arbitrary labels -/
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


namespace Double.Trial

variable {x y z : Trial t}

def matched (x y : Trial t) (n : ℕ) : Prop :=
  x.agrees y n ∧ y.energy=x.energy ∧ y.spin=x.spin

def moving (x : Trial t) := deriv x.size t≠0

lemma matched.refl (x : Trial t) (n : ℕ) : x.matched x n :=
  ⟨x.refl n,rfl,rfl⟩

lemma matched.symm (h : x.matched y n) : y.matched x n :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩

lemma matched.trans (h : x.matched y n) (k : y.matched z n) : x.matched z n :=
  ⟨h.1.trans k.1,k.2.1.trans h.2.1,k.2.2.trans h.2.2⟩

lemma matched.mono {m : ℕ} (h : x.matched y n) (hl : m≤n) : x.matched y m :=
  ⟨h.1.mono hl,h.2⟩

namespace View

variable (j : x.View) (k : y.View)

def angle := aspect (jacobi j.mass j.path t) j.ray

def secondEnergy := x.energy-Impact.internal j.mass x.energy j.path t/5

lemma change : Renamed x.mass x.start x.speed x.path j.mass j.start j.speed j.path :=
  Or.inl j.cycle

lemma energy_eq : x.energy=j.mass.energyOf j.start j.speed := j.change.energy

lemma spin_eq : x.spin=spinSquare j.mass j.start j.speed := (spin_relabel j.cycle).symm

lemma size_eq : x.size=inertiaAt j.mass j.path := j.change.inertia

lemma valid : MaximalFlight j.mass j.start j.speed x.life j.path := j.cycle.maximal x.valid

lemma transport (h : x.agrees y n) :
    Jet n (inertiaAt j.mass j.path) t (inertiaAt k.mass k.path) t := by
  rw [←j.size_eq,←k.size_eq]
  exact h

lemma guard (h : x.matched y n) :
    Guard j.mass j.start j.speed j.path t (k.mass.energyOf k.start k.speed)
      (spinSquare k.mass k.start k.speed) :=
  Or.inl ⟨by rw [←j.energy_eq,←k.energy_eq,h.2.1],by rw [←j.spin_eq,←k.spin_eq,h.2.2]⟩

lemma compare (h : x.matched y 14) : Match j.mass k.mass j.angle k.angle :=
  (measurement j.valid k.valid j.site k.site (j.guard k h) (j.transport k h.1)).1

lemma same_ratio (h : x.matched y 16) (he : ratioOf j.mass=ratioOf k.mass) : x.same y :=
  (j.cycle.left (k.cycle.right
    (recover j.valid k.valid j.site k.site (j.guard k h) (j.transport k h.1) he))).orbit
      x.valid y.valid (regular_launch x.valid) (regular_launch y.valid)

lemma eight (h : x.agrees y 13) :
    Eight (inertiaAt j.mass j.path) t (inertiaAt k.mass k.path) t :=
  ((j.site.jet_iff_nine j.valid k.valid k.site.here).mp (j.transport k h)).eight

include k in
lemma energies (h : x.agrees y 13) (hd : x.moving) :
    y.energy=x.energy ∨ y.energy=j.secondEnergy := by
  have hj := j.site.fingerprint j.valid
  have hk := (j.eight k h).seven.symm.fingerprint (k.site.fingerprint k.valid)
  unfold moving at hd
  rw [j.size_eq] at hd
  rw [secondEnergy,j.energy_eq,k.energy_eq]
  rcases hj.info hk hd with ha|ha
  · exact Or.inl ha.2.1
  exact Or.inr ha.2.1

include j k in
lemma supplied (h : x.agrees y 13) (hd : x.moving)
    (he : y.energy=x.energy ∨ y.spin=x.spin) :
    y.energy=x.energy ∧ y.spin=x.spin := by
  unfold moving at hd
  rw [j.size_eq] at hd
  rw [j.energy_eq,k.energy_eq,j.spin_eq,k.spin_eq] at he ⊢
  exact Guard.both (Or.inr ⟨hd,he.imp_right Or.inl⟩) j.valid k.valid j.site k.site (j.eight k h)

include j k in
lemma moves (h : x.agrees y 13) (hd : x.moving) : y.moving := by
  unfold moving at hd ⊢
  rw [j.size_eq,(j.eight k h).seven.rate,←k.size_eq] at hd
  exact hd

end View
end Double.Trial

end ThreeBody.Space.Tidal.LongRange.Impact
