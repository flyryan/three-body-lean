module

public import ThreeBody.SpaceFlyoutScalar
public import ThreeBody.SpaceFlyoutConvex

/-! # A single local test gives a complete tail, even through binary contacts -/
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

/-- The relevant part of maximality is that a finite right endpoint
requires total collapse. The position there need not be known. -/
structure Journey (M : Masses) (e : ℝ) (D : Set ℝ) (f : ℝ → Triple3) : Prop extends
    Flight M e D f where
  endpt : BddAbove D → ∃ x, Tendsto f (𝓝[<] (sSup D)) (𝓝 (diag x))

lemma journey (H : MaximalFlight M Q V D f) :
    Journey M (M.energyOf Q V) D f :=
  ⟨H.flight,fun hb => ⟨_,H.ends.1 hb⟩⟩

lemma Short.law (h : Short M e L) (H : Flight M e D f) :
    Law (Detection.gravity M) D (distance M L f) (radialSpeed M f) where
  pos := Detection.positive_gravity M
  cont _ ht := (gap_continuous M L).continuousAt.comp (H.laws _ ht).cont
  motion _ ht hp := ⟨h.distance_deriv H ht hp,_,h.speed_deriv H ht hp,h.lower hp⟩

/-- A local test for the named ejection channel. -/
def Signal (M : Masses) (L : ℝ) (f : ℝ → Triple3) (T : ℝ) : Prop :=
  Pass (Detection.gravity M) (distance M L f) (radialSpeed M f) T

/-- Information about every future time, including subsequent
collisions within the bounded pair. -/
structure Exit (M : Masses) (D : Set ℝ) (f : ℝ → Triple3) (L T v : ℝ) : Prop where
  initial : 0 < distance M L f T
  pace : 0 < v
  future : Ici T ⊆ D
  pair_bound : ∀ t ≥ T, innerRadius (f t) ≤ L
  far : ∀ t ≥ T, distance M L f T + v*(t-T) ≤ distance M L f t
  speed : ∀ t ≥ T, v < radialSpeed M f t
  margin : ∀ t ≥ T, v^2 ≤ reserve (Detection.gravity M) (distance M L f) (radialSpeed M f) t

lemma Signal.unbounded (i : Signal M L f T) (H : Journey M e D f)
    (h : Short M e L) (ht : T ∈ D) : ¬ BddAbove D := by
  intro hb
  obtain ⟨x,hx⟩ := H.endpt hb
  obtain ⟨u,h₁,h₂⟩ := (eventually_mem_nhdsWithin.and
    (eventually_mem_set.mpr (H.isOpen.mem_nhds ht) |>.filter_mono
      (nhdsWithin_le_nhds (s := Ioi T)))).exists
  have hh : T < sSup D := lt_of_lt_of_le h₁ (le_csSup hb h₂)
  have hz : Tendsto (fun u => separation (f u)) (𝓝[<] (sSup D)) (𝓝 0) := by
    simpa only [Function.comp_def,separation,diag,sub_self,norm_zero,min_self] using
      ((separation_continuous.tendsto _).comp hx)
  obtain ⟨s,hs,hn⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hh)).and
    (hz.eventually (gt_mem_nhds h.pos))).exists
  obtain ⟨r,hr,hsr⟩ := exists_lt_of_lt_csSup (show D.Nonempty from ⟨T,ht⟩) hs.2
  have hd := H.interval.Icc_subset ht hr (show s ∈ Icc T r from ⟨hs.1.le,hsr.le⟩)
  obtain ⟨v,hv,he⟩ := Pass.speed i
  have hm := ((h.law H.toFlight).forward i hv he.le hs.1.le (H.interval.Icc_subset ht hd)).1
  have hp : 0 < distance M L f s := lt_of_lt_of_le (add_pos_of_pos_of_nonneg
    (Pass.far i) (mul_nonneg hv.le (sub_nonneg.mpr hs.1.le))) hm
  exact hn.not_ge ((le_add_of_nonneg_left hp.le).trans (gap_sep M L (f s)))

theorem Signal.exit (i : Signal M L f T) (H : Journey M e D f)
    (h : Short M e L) (ht : T ∈ D) :
    ∃ v, v^2 = reserve (Detection.gravity M) (distance M L f) (radialSpeed M f) T ∧
      Exit M D f L T v := by
  obtain ⟨v,hv,he⟩ := Pass.speed i
  have full : Ici T ⊆ D := by
    intro t ht'
    obtain ⟨s,hs,hst⟩ := not_bddAbove_iff.mp (i.unbounded H h ht) t
    exact H.interval.Icc_subset ht hs ⟨ht',hst.le⟩
  have hf (t : ℝ) (ht' : T ≤ t) :=
    (h.law H.toFlight).forward i hv he.le ht' (H.interval.Icc_subset ht (full ht'))
  refine ⟨v,he,Pass.far i,hv,full,?_,fun t ht => (hf t ht).1,
    fun t ht => (hf t ht).2.1,fun t ht => (hf t ht).2.2⟩
  intro t ht'
  have hp := lt_of_lt_of_le (add_pos_of_pos_of_nonneg (Pass.far i)
    (mul_nonneg hv.le (sub_nonneg.mpr ht'))) (hf t ht').1
  exact h.small (H.laws t (full ht')) ((lt_add_of_pos_left _ hp).trans_le (gap_sep M L (f t)))

end Ejection
end Tidal

end ThreeBody.Space
