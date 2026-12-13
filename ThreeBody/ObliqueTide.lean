module

public import ThreeBody.ObliqueTime

/-! # The leading radial tidal field and its energy contribution -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

/-- The radial acceleration perturbation is ε³ a f. The instantaneous angle
is used here, so this condition also applies in the rapid final turn. -/
def Tidal (P : Track) (lam δ : ℝ) : Prop :=
  ∀ t ∈ Ioo 0 P.T, |P.f t - lam * (1 - 3 * P.C t ^ 2)| ≤ δ

def quad (lam c : ℝ) := lam * (3*c^2-1)

def exchange (P : Track) (s m t : ℝ) :=
  drift P s t / P.ε^3 + m * (1 - P.a t ^ 2)

def exchangeRate (P : Track) (m t : ℝ) :=
  2 * ((P.f t + m) * (P.a t * P.u t) + P.g t * P.S t * P.H t)

lemma Near.exchange_sample (N : Near P s lam K Tmax c)
    (m : ℝ) (ht : t ∈ Icc 0 P.T) :
    ∃ z ∈ Ioo 0 P.T, exchange P s m t = exchangeRate P m z * t := by
  have hz : exchange P s m 0 = 0 := by simp [exchange,drift,N.zero,N.unit,N.rest]
  rcases ht.1.eq_or_lt with he | hp
  · obtain ⟨x,hx,hx'⟩ := exists_between N.time
    exact ⟨x,⟨hx,hx'⟩,by rw [← he, hz, mul_zero]⟩
  have hc : ContinuousOn (exchange P s m) (Icc 0 P.T) :=
    (N.drift_cont.div_const _).add
      (continuousOn_const.mul (continuousOn_const.sub (N.ac.pow 2)))
  have hd (z : ℝ) (hh : z ∈ Ioo 0 P.T) :
      HasDerivAt (exchange P s m) (exchangeRate P m z) z := by
    have he := N.small
    convert! ((N.drift_deriv hh).div_const (P.ε^3)).add
      ((((N.da z hh).pow 2).const_sub 1).const_mul m) using 1
    unfold exchangeRate
    field_simp
    ring
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (exchange P s m) (exchangeRate P m) hp
    (hc.mono (Icc_subset_Icc_right ht.2)) (fun _ h => hd _ (Ioo_subset_Ioo_right ht.2 h))
  rw [hz,sub_zero,sub_zero,eq_div_iff hp.ne'] at he
  exact ⟨x,Ioo_subset_Ioo_right ht.2 hx,he.symm⟩
namespace Family
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ}
variable (A : Family L p s lam K Tmax c d)
include A

/-- Retain the refinement relation to pass additional field hypotheses. -/
lemma by_refinement {y : ι → ℝ} {v : ℝ}
    (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T)
    (hy : ∀ (l : Filter ι) (z r h : ℝ), l ≤ L →
      Site l p x s lam K Tmax c d z r h → Tendsto y l (𝓝 v)) :
    Tendsto y L (𝓝 v) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro U hu
  have B := A.restrict hu
  have hi := hx.filter_mono hu
  obtain ⟨z,hz,ha⟩ := cluster U (lo := 0) (hi := K) (x := fun i => (p i).a (x i)) (by
    filter_upwards [B.near,hi] with i N ht
    exact ⟨(N.gap _ (Ioo_subset_Ico_self ht)).le,N.radius _ ht⟩)
  obtain ⟨r,hr,hc⟩ := cluster U (lo := c/2) (hi := 1) (x := fun i => (p i).C (x i)) (by
    filter_upwards [B.near,hi] with i N ht
    have ht' := Ioo_subset_Ico_self ht
    exact ⟨(N.cos_floor ht').le,(le_abs_self _).trans (N.on_circle ht').1⟩)
  obtain ⟨h,hh,hs⟩ := cluster U (lo := 0) (hi := 1) (x := fun i => (p i).S (x i)) (by
    filter_upwards [B.near,hi] with i N ht
    have ht' := Ioo_subset_Ico_self ht
    exact ⟨(N.sine _ ht').le,(le_abs_self _).trans (N.on_circle ht').2⟩)
  exact hy _ z r h hu ⟨B,inferInstance,hi,hz,hr,hh,ha,hc,hs⟩


lemma H_sq_scaled (hx : ∀ᶠ i in L, x i ∈ Icc 0 (p i).T) :
    Tendsto (fun i => (p i).H (x i)^2 / (p i).ε^3) L (𝓝 0) := by
  have hz := (A.H_zero hx).zero_mul_isBoundedUnder_le
    (g := fun i => (p i).H (x i) / (p i).ε^3) (by
      refine ⟨K^3 * Tmax,?_⟩
      change ∀ᶠ i in L, ‖(p i).H (x i) / (p i).ε^3‖ ≤ K^3 * Tmax
      filter_upwards [A.near,hx] with i N ht
      rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos N.small 3),
        div_le_iff₀ (pow_pos N.small 3)]
      exact (N.H_small ht).trans_eq (by ring))
  simpa only [← mul_div_assoc,sq] using hz

end Family

end ThreeBody.Release.Oblique
