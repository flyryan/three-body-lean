module

public import ThreeBody.SpatialTripleLimitFall

/-! # Every nonradial velocity on the circle has a complete future -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace TripleLimit
variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {f : ℝ → Triple3}
  {T s t u v G a b x y : ℝ} {n : ℕ}

open Horizon Horizon.PositiveTime

lemma transverse (h : Sundman.contracts here (speed a b)) : b=0 := by
  obtain ⟨c,_,hl,_⟩ := h
  have hy := congrArg (fun x : E => x 2) hl
  norm_num [speed,leftGap,mirror,here] at hy
  linarith only [hy]

variable (hg : 0<G)
variable (hle : G≤9*√2)

lemma total (H : MaximalFlight (masses G hg) here (speed a b) D f) (hb : BddAbove D) :
    Sundman.EventuallyCollides (masses G hg) here (speed a b) := by
  obtain ⟨z,hz⟩ := start (masses G hg) here (speed a b) ordinary
  rw [(H.unique (hz.maximal ordinary)).1] at hb
  have hh := hz.motion.total hb hz.regular
  exact ⟨_,_,_,hh,by rw [hz.motion.starts.1,hz.positions,placed],
    by rw [hz.motion.starts.2,hz.velocities,still]⟩

include hle in
theorem complete (hs : a^2+b^2=1) (hb : b≠0)
    (H : MaximalFlight (masses G hg) here (speed a b) D f) : Ici 0 ⊆ D := by
  have h : ¬BddAbove D :=
    fun hd => hb (transverse ((total hg H hd).contracts equilateral (sign hg hle hs)))
  intro t ht
  obtain ⟨s,hk,hv⟩ := not_bddAbove_iff.mp h t
  exact H.flight.interval.Icc_subset H.flight.origin hk ⟨ht,hv.le⟩

include hle in
theorem ends (H : MaximalFlight (masses G hg) here (speed 1 0) D f) :
    D=Iio (date G) ∧ Tendsto f (𝓝[<] (date G)) (𝓝 0) := by
  have he := sign hg hle (a:=1) (b:=0) (by norm_num)
  have hd : (masses G hg).relative here (speed 1 0)<0 := by rw [rate];norm_num
  rw [←when hg]
  refine ⟨interval ordinary he hd H (aligned hg),?_⟩
  have ht := aligned_end ordinary he hd H (aligned hg)
  rw [center,balance,smul_zero,add_zero] at ht
  exact ht

end TripleLimit
end ThreeBody.Space
