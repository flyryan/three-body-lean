module

public import ThreeBody.SpaceFlyoutGain

/-! # Physical inertia and distance through the singular clock -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace BoundedPair
open Detection (outerRadius innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos)
open Ejection (separation jacobi radialSpeed radialAccel weight force Pass Law reserve Journey)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}
variable {z : ℝ → Phase}

lemma position_eq (H : Follows M e D f z) (ht : clock M e z t ∈ D) :
    pos M (z t) = centered M (f (clock M e z t)) :=
  (H.run.point t).symm.trans (H.position ht)

lemma pair_eq (H : Follows M e D f z) (ht : clock M e z t ∈ D) :
    innerRadius (pos M (z t)) = innerRadius (f (clock M e z t)) := by
  rw [position_eq H ht]
  simp only [innerRadius,pair,centered,Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right]

lemma inertia_eq (H : Follows M e D f z) (ht : clock M e z t ∈ D) :
    inertia M (z t) = M.spread (f (clock M e z t)) := by
  rw [inertia,position_eq H ht,centered_spread]

/-- Uniform lower parabola in physical time, with a single linear
term shared by all endpoints. The starting instant may be singular. -/
theorem parabola (H : Flight M e D f) (hs : 0 ≤ S) (hi : S ∈ D) :
    ∃ j, ∀ t ≥ S, t ∈ D → (∀ u ∈ Icc S t, innerRadius (f u) ≤ B) →
      M.spread (f S) + 2*j*(t-S) + (2*e + binding M/B)*(t-S)^2 ≤ M.spread (f t) := by
  obtain ⟨z,A⟩ := H.follows
  obtain ⟨s,hs'⟩ := A.lives hi
  have hn := A.run.increasing.le_iff_le.mp (show clock M e z 0 ≤ clock M e z s by
    rw [clock_zero,hs']; exact hs)
  refine ⟨radial (z s),?_⟩
  intro u hu hd hb
  obtain ⟨t,ht⟩ := A.lives hd
  have hst := A.run.increasing.le_iff_le.mp (show clock M e z s ≤ clock M e z t by
    rw [hs',ht]; exact hu)
  have hp (v : ℝ) (hv : v ∈ Icc s t) : innerRadius (pos M (z v)) ≤ B := by
    have hm : clock M e z v ∈ Icc S u := by
      rw [←hs',←ht]
      exact ⟨A.run.increasing.monotone hv.1,A.run.increasing.monotone hv.2⟩
    rw [pair_eq A (H.interval.Icc_subset hi hd hm)]
    exact hb _ hm
  have ha := inertia_gain A.run hn hst hp
  rw [inertia_eq A (t:=s) (by rw [hs']; exact hi),inertia_eq A (t:=t) (by rw [ht]; exact hd),hs',ht] at ha
  exact ha

/-- Eliminate inner motion without inverting r or assuming an angular momentum. -/
lemma outer_gain (H : Flight M e D f) (hs : 0 ≤ S)
    (hd : Ici S ⊆ D) (hb : ∀ u ≥ S, innerRadius (f u) ≤ B) :
    ∃ a b, ∀ t ≥ S, a + b*t + (2*e + binding M/B)*t^2 ≤ outerMass M*rho M f t^2 := by
  obtain ⟨j,hj⟩ := parabola (B:=B) H hs (hd (show S ∈ Ici S from le_rfl))
  refine ⟨M.spread (f S)-2*j*S+(2*e+binding M/B)*S^2-innerMass M*B^2,
    2*j-2*(2*e+binding M/B)*S,?_⟩
  intro t ht
  have hw := hj t ht (hd ht) (fun u hu => hb u hu.1)
  rw [Flyout.kinetic_identity M (f t)] at hw
  have hz := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb t ht) 2)
    (inner_pos M).le
  unfold rho
  linarith only [hz,hw]

end BoundedPair
end Tidal

end ThreeBody.Space
