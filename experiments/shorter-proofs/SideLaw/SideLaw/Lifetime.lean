module

public import SideLaw.Readings

/-! # Determining the lifetime by continuity at a total collision -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Newton

open ThreeBody.Release
variable {M : Masses} {t : ℝ} {Q V : Triple3} {F : ℝ → Triple3} {D : Set ℝ}

lemma end_limit (H : MaximalFlight M Q V D F) (ht : t ∈ _root_.closure D) (ho : t ∉ D) :
    Tendsto F (𝓝[D] t) (𝓝 (diag (M.center Q + t • M.center V))) := by
  have hi := H.flight.interval.ordConnected
  have hz := H.flight.origin
  have hn : D.Nonempty := ⟨0,hz⟩
  rcases le_total (0:ℝ) t with hp|hp
  · have hl : D ⊆ Iio t := fun a ha =>
      show a < t from lt_of_not_ge fun h => ho (hi.out hz ha ⟨hp,h⟩)
    have hb : BddAbove D := ⟨t,fun a ha => (hl ha).le⟩
    have he : sSup D = t := le_antisymm (csSup_le hn (fun a ha => (hl ha).le))
      ((closure_minimal (show D ⊆ Iic (sSup D) from fun _ => le_csSup hb) isClosed_Iic) ht)
    have h := H.ends.1 hb
    rw [he] at h
    exact h.mono_left (nhdsWithin_mono t hl)
  have hl : D ⊆ Ioi t := fun a ha =>
    show t < a from lt_of_not_ge fun h => ho (hi.out ha hz ⟨h,hp⟩)
  have hb : BddBelow D := ⟨t,fun a ha => (hl ha).le⟩
  have he : sInf D = t := le_antisymm
    ((closure_minimal (show D ⊆ Ici (sInf D) from fun _ => csInf_le hb) isClosed_Ici) ht)
    (le_csInf hn (fun a ha => (hl ha).le))
  have h := H.ends.2 hb
  rw [he] at h
  exact h.mono_left (nhdsWithin_mono t hl)

end ThreeBody.Space.Newton

namespace ThreeBody.Space.Tidal.LongRange

open ThreeBody.Release

def inertiaAt (M : Masses) (f : ℝ → Triple3) (t : ℝ) := M.spread (f t)

end ThreeBody.Space.Tidal.LongRange

namespace ThreeBody.Space.Signal

open ThreeBody.Release
open Tidal.LongRange (inertiaAt)
variable {M N : Masses} {X Y V W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3} {x t : ℝ}

lemma spread_cont (M : Masses) : Continuous (M.spread (E := E)) := by
  unfold Masses.spread Masses.relative
  fun_prop

lemma inside_limit (H : MaximalFlight M X V D f) (ht : t ∈ D) :
    ContinuousAt (inertiaAt M f) t :=
  (spread_cont M).continuousAt.comp (H.flight.laws t ht).cont

lemma boundary_limit (H : MaximalFlight M X V D f)
    (ht : t ∈ _root_.closure D) (ho : t ∉ D) :
    Tendsto (inertiaAt M f) (𝓝[D] t) (𝓝 0) := by
  let u := M.center X + t • M.center V
  have he : M.spread (diag u) = 0 := by simp [Masses.spread,Masses.relative,diag]
  rw [←he]
  exact (spread_cont M).continuousAt.tendsto.comp (Newton.end_limit H ht ho)

theorem inclusion (H : MaximalFlight M X V D f) (K : MaximalFlight N Y W F g)
    (he : EqOn (inertiaAt M f) (inertiaAt N g) (D ∩ F)) : D ⊆ F := by
  refine H.flight.interval.subset_of_closure_inter_subset K.flight.isOpen
    ⟨0,H.flight.origin,K.flight.origin⟩ ?_
  rintro t ⟨ht,hd⟩
  by_contra h
  have : NeBot (𝓝[F] t) := mem_closure_iff_nhdsWithin_neBot.mp ht
  have hh : inertiaAt N g =ᶠ[𝓝[F] t] inertiaAt M f := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (H.flight.isOpen.mem_nhds hd)] with u hf hu
    exact (he ⟨hu,hf⟩).symm
  have heq := tendsto_nhds_unique
    ((boundary_limit K ht h).congr' hh) (inside_limit H hd).continuousWithinAt
  exact (H.flight.laws t hd).apart.ne heq

theorem same_interval (H : MaximalFlight M X V D f) (K : MaximalFlight N Y W F g)
    (he : EqOn (inertiaAt M f) (inertiaAt N g) (D ∩ F)) : D = F :=
  Subset.antisymm (inclusion H K he)
    (inclusion K H (by rw [inter_comm];exact he.symm))

end ThreeBody.Space.Signal
