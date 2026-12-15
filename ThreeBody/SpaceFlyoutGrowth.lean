module

public import ThreeBody.SpaceFlyoutAdmission

/-! # Positive linear separation and the two-observation test -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Ejection
open Detection (outerRadius innerRadius gravity rho slope height)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}

/-- A designated body leaves both companions with a linear lower
bound. No lower or upper bound on the internal distance is imposed. -/
def Ejected (D : Set ℝ) (f : ℝ → Triple3) : Prop :=
  ∃ T c : ℝ, 0 < c ∧ Ici T ⊆ D ∧ ∀ t ≥ T, c*t ≤ separation (f t)

/-- A pair of position measurements. -/
def Faster (M : Masses) (L : ℝ) (D : Set ℝ) (f : ℝ → Triple3) : Prop :=
  ∃ s ∈ D, ∃ t ∈ D, s < t ∧
    Detection.height (distance M L f s) + Detection.slope M*(t-s) <
      Detection.height (distance M L f t)

lemma Exit.distant (h : Exit M D f L T v) (ht : T ≤ t) :
    0 < distance M L f t :=
  (add_pos_of_pos_of_nonneg h.initial (mul_nonneg h.pace.le (sub_nonneg.mpr ht))).trans_le
    (h.far t ht)

lemma Exit.signal (h : Exit M D f L T v) (ht : T ≤ t) : Signal M L f t := by
  refine ⟨h.distant ht,h.pace.trans (h.speed _ ht),?_⟩
  exact sub_pos.mp ((pow_pos h.pace 2).trans_le (h.margin t ht))

lemma Exit.escapes (h : Exit M D f L T v) (hL : 0 ≤ L) : Ejected D f := by
  refine ⟨max T (2*T),v/2,div_pos h.pace two_pos,
    (Ici_subset_Ici.mpr (le_max_left _ _)).trans h.future,?_⟩
  intro t ht
  obtain ⟨hs,hw⟩ := max_le_iff.mp ht
  have hf : distance M L f t + L ≤ separation (f t) := gap_sep M L _
  linarith only [mul_le_mul_of_nonneg_left hw h.pace.le,h.initial,h.far t hs,hL,hf]

lemma Ejected.faster (i : Ejected D f) (H : Flight M e D f) (h : Short M e L) :
    Faster M L D f := by
  obtain ⟨T,c,hc,ha,hg⟩ := i
  let K := 2*(Detection.slope M+1)/c
  have hK : 0 < K := by have := Detection.slope_pos M; unfold K; positivity
  have he : Tendsto (fun t : ℝ => c*t) atTop atTop := tendsto_id.const_mul_atTop hc
  obtain ⟨t,ht,hx,hy,hz,hq⟩ := ((eventually_gt_atTop T).and
    ((eventually_gt_atTop (Detection.height (distance M L f T)-Detection.slope M*T)).and
    ((he.eventually (eventually_gt_atTop (6*L))).and
    ((he.eventually (eventually_ge_atTop (K^2+3*L))).and
      (eventually_ge_atTop (0:ℝ)))))).exists
  have hm := (hg t ht.le).trans (h.span (H.laws t (ha ht.le)))
  have hp : 0 < gap M L (f t) := by
    by_contra! hh
    rw [max_eq_left hh] at hm
    linarith only [hm,hy,h.pos]
  rw [max_eq_right hp.le] at hm
  have hu : c*t/2 ≤ distance M L f t := by unfold distance; linarith only [hm,hy]
  have hw : K ≤ √(distance M L f t) := by
    apply Real.le_sqrt_of_sq_le
    unfold distance
    linarith only [hm,hz]
  have h₁ := mul_le_mul hu hw hK.le hp.le
  have h₂ : c*t/2*K = (Detection.slope M+1)*t := by unfold K; field_simp
  rw [h₂] at h₁
  refine ⟨T,ha le_rfl,t,ha ht.le,ht,?_⟩
  change Detection.height (distance M L f T) + _ <
    distance M L f t * √(distance M L f t)
  linarith only [h₁,hx]

lemma Faster.observation (i : Faster M L D f) (H : Flight M e D f) (h : Short M e L) :
    ∃ t ∈ D, Signal M L f t := by
  obtain ⟨s,hs,t,ht,hst,hg⟩ := i
  have hd := H.interval.Icc_subset hs ht
  have hl := h.law H
  obtain ⟨u,hu,hd',hw,hk⟩ := Detection.fast_secant (p:=distance M L f) (q:=radialSpeed M f)
    (fun u hx => (hl.cont u (hd hx)).continuousWithinAt) hst
    (fun u hx he => (hl.motion u (hd (Ioo_subset_Icc_self hx)) he).1)
    (mul_pos two_pos hl.pos) hg
  exact ⟨u,hd (Ioo_subset_Icc_self hu),hd',hw,hk⟩

lemma Signal.escape (i : Signal M L f t) (H : Journey M e D f)
    (h : Short M e L) (ht : t ∈ D) : Ejected D f := by
  obtain ⟨_,_,hi⟩ := i.exit H h ht
  exact hi.escapes h.pos.le

end Ejection
end Tidal

end ThreeBody.Space
