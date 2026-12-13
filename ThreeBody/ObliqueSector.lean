module

public import ThreeBody.ObliqueSeparation

/-! # A single normalization up to either flat end of the angle interval -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

def factor (P : Track) (M : ℝ) :=
  P.C 0 + P.ε * (7*M/16) * (1 - 5 * P.C 0^2)

def side (P : Track) := if 0 < P.a P.T then P.C P.T else 0

/-- Normalize by the initial sine, never by a vanishing terminal sine. -/
def sineRatio (P : Track) (t : ℝ) := P.S t / P.S 0
def reducedH (P : Track) (t : ℝ) := P.H t / P.S 0
def reducedY (P : Track) (s t : ℝ) := Y P s t / P.S 0

structure Sector (P : Track) (s K Tmax : ℝ) : Prop extends Band P s K Tmax where
  same : 1/4 ≤ |P.C 0| →
    ∀ t ∈ Ico 0 P.T, 0 ≤ P.C t * P.C 0 ∧ 0 ≤ P.H t * P.C t

lemma Band.axial (N : Band P s K Tmax) (hl : 0 < lam) (hg : Close P lam (lam*(1/4)))
    (h : 1/4 ≤ P.C 0) (ht : t ∈ Ico 0 P.T) :
    0 ≤ P.C t * P.C 0 ∧ 0 ≤ P.H t * P.C t := by
  have A : Near P s lam K Tmax (1/4) :=
    ⟨N.toLaw,N.toControl,N.strength,hl,N.bound,N.cap,by norm_num,
      lt_of_lt_of_le (by norm_num) h,hg⟩
  have hp : 0 ≤ P.C t := le_trans (by norm_num) (A.cos_floor ht).le
  have hs := A.H_inc.monotoneOn N.start ht ht.1
  rw [N.zero] at hs
  exact ⟨mul_nonneg hp ((by norm_num : (0:ℝ) ≤ 1/4).trans h),mul_nonneg hs hp⟩

lemma Band.sector (N : Band P s K Tmax) (hl : 0 < lam) (hg : Close P lam (lam*(1/4))) :
    Sector P s K Tmax := by
  refine ⟨N,?_⟩
  intro h t ht
  rcases le_abs.mp h with hpos | hneg
  · exact N.axial hl hg hpos ht
  have nf : Band (flip P) s K Tmax :=
    ⟨N.flip_law,N.flip_control,N.strength,N.bound,N.cap⟩
  have hs := nf.axial hl hg.flip_close (show 1/4 ≤ (flip P).C 0 from hneg) ht
  simpa only [flip,Pi.neg_apply,neg_mul_neg] using hs

namespace Window
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M δ v : ℝ}
variable (A : Window L p s lam K Tmax M)
include A

lemma sector : ∀ᶠ i in L, Sector (p i) s K Tmax := by
  have hh := A.thin.const_mul (width lam M K)
  rw [mul_zero] at hh
  have hl := A.grav
  filter_upwards [A.band,A.expansion 1 one_pos,
    hh.eventually (gt_mem_nhds (by positivity : 0 < lam*(1/4)))] with i N he ht
  exact N.sector hl (fun _ hx => (N.close_of_expansion he _ hx).trans (le_of_lt ht))

end Window

namespace Sector
variable (N : Sector P s K Tmax)
include N

lemma sine0 : 0 < P.S 0 := N.sine _ N.start

lemma axial_sine (hc : 1/4 ≤ |P.C 0|) : AntitoneOn P.S (Ico 0 P.T) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ico _ _) N.Sc
  · intro t ht
    rw [interior_Ico] at ht
    exact (N.dS t ht).differentiableAt.differentiableWithinAt
  intro t ht
  rw [interior_Ico] at ht
  rw [(N.dS t ht).deriv,neg_mul,neg_mul]
  have hh := (N.same hc t (Ioo_subset_Ico_self ht)).2
  have := (N.recoil t ht).1
  exact neg_nonpos.mpr (mul_nonneg hh (by positivity))

lemma ratio (ht : t ∈ Ico 0 P.T) : 0 < sineRatio P t ∧ sineRatio P t ≤ 2 := by
  have hs := N.sine0
  refine ⟨div_pos (N.sine _ ht) hs, (div_le_iff₀ hs).mpr ?_⟩
  by_cases h : 1/4 ≤ |P.C 0|
  · exact (N.axial_sine h N.start ht ht.1).trans (by linarith only [hs])
  have hc := abs_lt.mp (lt_of_not_ge h)
  have hp : 1 ≤ 2 * P.S 0 := by nlinarith only [hc.1,hc.2,N.circle _ N.start,hs]
  exact ((le_abs_self _).trans (N.on_circle ht).2).trans hp

lemma ratio_bound (ht : t ∈ Ico 0 P.T) : |sineRatio P t| ≤ 2 :=
  (abs_of_pos (N.ratio ht).1).trans_le (N.ratio ht).2

lemma cos_product (ht : t ∈ Ico 0 P.T) : -(1/4) ≤ P.C t * P.C 0 := by
  by_cases h : 1/4 ≤ |P.C 0|
  · exact le_trans (by norm_num) (N.same h t ht).1
  exact (abs_le.mp (unit_left (N.on_circle ht).1 (lt_of_not_ge h).le)).1

end Sector

end ThreeBody.Release.Oblique
