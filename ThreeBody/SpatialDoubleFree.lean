module

public import ThreeBody.SpatialDoubleFour

/-! # When the binary energy sign is fixed by the observations -/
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

/-- A sufficient test on the actual collision only. Its inputs
refer to the physical orbit, and impose no conditions on competitors. -/
def SignalTest (x : Trial t) := x.hit ∧ x.moving ∧
  ∃ j : x.View,
    Decisive x.size t (signature j.mass) j.localEnergy (√(marker j.mass)) x.spin ∨
    j.localEnergy=0

lemma SignalTest.force (hx : x.SignalTest) (h : x.agrees y n) (hn : 13≤n) : x.matched y n := by
  obtain ⟨hp,hm,j,hj⟩ := hx
  obtain ⟨k⟩ := y.view (h.hit (le_trans (by decide : 4≤13) hn) hp)
  unfold moving at hm
  unfold View.localEnergy at hj
  rw [j.size_eq] at hm
  rw [j.size_eq,j.spin_eq] at hj
  refine ⟨h,?_⟩
  rw [j.energy_eq,k.energy_eq,j.spin_eq,k.spin_eq]
  exact Guard.both (Or.inr ⟨hm,Or.inr (Or.inr hj)⟩)
    j.valid k.valid j.site k.site (j.eight k (h.mono hn))

theorem two_free (hx : x.SignalTest) :
    ∃ y : Trial t, x.agrees y 16 ∧ ∀ z : Trial t, x.agrees z 16 → x.same z ∨ y.same z := by
  obtain ⟨y,hy,h⟩ := two hx.1
  exact ⟨y,hy.1,fun z hz => h z (hx.force hz (by decide))⟩

def ExactlyTwo (x y : Trial t) (n : ℕ) :=
  x.hit ∧ y.hit ∧ x.matched y n ∧ ¬x.same y ∧
    ∀ z : Trial t, x.matched z n → x.same z ∨ y.same z

def ExactlyTwoFree (x y : Trial t) (n : ℕ) :=
  x.hit ∧ y.hit ∧ x.agrees y n ∧ ¬x.same y ∧
    ∀ z : Trial t, x.agrees z n → x.same z ∨ y.same z

theorem matched.exactly (hy : x.matched y n) (hn : 16≤n) (hx : x.hit)
    (hd : ¬x.same y) : x.ExactlyTwo y n :=
  ⟨hx,hy.1.hit (le_trans (by decide : 4≤16) hn) hx,hy,hd,fun _ hz =>
    ((hy.mono hn).triangle (hz.mono hn) hx).resolve_left hd⟩

theorem ExactlyTwo.free (h : x.ExactlyTwo y n) (hn : 13≤n) (hx : x.SignalTest) :
    x.ExactlyTwoFree y n :=
  ⟨h.1,h.2.1,h.2.2.1.1,h.2.2.2.1,fun _ hz => h.2.2.2.2 _ (hx.force hz hn)⟩

end Double.Trial

end ThreeBody.Space.Tidal.LongRange.Impact
