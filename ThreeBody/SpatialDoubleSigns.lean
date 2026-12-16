module

public import ThreeBody.SpatialDoubleTwoOrbits

/-! # One scalar and the sign of the pair energy determine both conserved quantities -/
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

lemma conserved {e' m j k b h : ℝ}
    (hp : Fit p t a e h m j) (hq : Fit p t b e' h u k)
    (ha : deriv p t≠0 ∨ e'=e ∨ k=j) : e'=e ∧ k=j := by
  have hi := hp.positive
  have hu := (hp.magnitude hq).2.2
  have hv := (hp.sample.compare hq.sample).2
  rw [prediction,prediction] at hv
  have hs : 2*e*p t+j=2*e'*p t+k := by
    rw [exteriorFit,exteriorFit] at hu
    field_simp at hu
    linarith only [hu,hv]
  have he : e'=e := by
    rcases ha with hd|he|hj
    · rw [hp.exterior_eq hq hd] at hu
      linarith only [hu]
    · exact he
    apply mul_right_cancel₀ hi.ne'
    linarith only [hj,hs]
  rw [he] at hs
  exact ⟨he,(add_left_cancel hs).symm⟩

namespace Trial

variable {x y z : Trial t}

def sufficient (x y : Trial t) := x.moving ∨ y.energy=x.energy ∨ y.spin=x.spin

namespace View

variable (j : x.View) (k : y.View)

def localEnergy := Impact.internal j.mass (j.mass.energyOf j.start j.speed) j.path t

lemma magnitude (h : x.agrees y 13) : |j.localEnergy|=|k.localEnergy| :=
  ((j.site.fingerprint j.valid).fit.magnitude
    ((j.eight k h).seven.symm.fingerprint (k.site.fingerprint k.valid)).fit).2.1

lemma match_of_equal (h : x.agrees y 16) (hs : x.sufficient y)
    (he : j.localEnergy=k.localEnergy) : x.matched y 16 := by
  have hp := (j.site.fingerprint j.valid).fit
  have hq := ((j.eight k (h.mono (by decide))).seven.symm.fingerprint
    (k.site.fingerprint k.valid)).fit
  unfold localEnergy at he
  rw [←he] at hq
  unfold sufficient moving at hs
  rw [j.size_eq,j.energy_eq,k.energy_eq,j.spin_eq,k.spin_eq] at hs
  refine ⟨h,?_⟩
  rw [j.energy_eq,k.energy_eq,j.spin_eq,k.spin_eq]
  exact conserved hp hq hs

end View

lemma same_sign (j : x.View) (k : y.View) (l : z.View)
    (hy : x.agrees y 16) (hz : x.agrees z 16)
    (hs : x.sufficient y) (ht : x.sufficient z) (hu : y.sufficient z)
    (hh : ¬x.matched y 16) (hk : ¬x.matched z 16) :
    y.matched z 16 := by
  have ha := (abs_eq_abs.mp (j.magnitude k (hy.mono (by decide)))).resolve_left
    (fun he => hh (j.match_of_equal k hy hs he))
  have hb := (abs_eq_abs.mp (j.magnitude l (hz.mono (by decide)))).resolve_left
    (fun he => hk (j.match_of_equal l hz ht he))
  exact k.match_of_equal l (hy.symm.trans hz) hu (neg_injective (ha.symm.trans hb))

end Trial
end Double

end ThreeBody.Space.Tidal.LongRange.Impact
