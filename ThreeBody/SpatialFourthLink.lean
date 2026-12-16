module

public import ThreeBody.SpatialFourthResolution

/-! # Identifying the colliding pair without giving its labels -/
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
variable {x y d A B w : E} {e h ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {l v z : ℝ}


namespace FourthBand
variable (j : FourthBand M P V D f t d)
include j

lemma pair (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    {L : Masses} {X Y : Triple3} {v : ℝ → Triple3}
    (hl : Cycled N Q W g L X Y v) (hg : M.G=L.G)
    (hr : Guard M P V f t (N.energyOf Q W) (spinSquare N Q W))
    (hn : Enough n M (jacobi M f t) (deriv (jacobi M f) t) d)
    (h : Jet n (inertiaAt M f) t (inertiaAt N g) t)
    (ht : t∈F) (hc : lengthAt v t=0) :
    Reconstruction M N Q W D F f g Eq := by
  have hj : Renamed N Q W g L X Y v := Or.inl hl
  have hL := hl.maximal K
  obtain ⟨w,k⟩ := (Site.mk hL.flight ht hc).sight
  have hm := h
  rw [hj.inertia] at hm
  rw [hj.energy,←spin_relabel hl] at hr
  obtain ⟨ho,he,_⟩ := j.mass_list k H hL (hm.mono hn.1) hr hg
  have hv := hj.energy.trans he
  have hh {B : Masses} {U R : Triple3} {u : ℝ → Triple3} (hb : Renamed N Q W g B U R u)
      (hu : lengthAt u t=0) (he : M=B) : Reconstruction M N Q W D F f g Eq := by
    subst B
    have hB := hb.maximal K
    obtain ⟨w',k'⟩ := (Site.mk hB.flight ht hu).sight
    have hψ := hb.energy.symm.trans hv
    rw [hψ] at k'
    rw [hb.inertia] at h
    exact hb.reconstruct K (s:=t) (t:=t) rfl (j.aligned k' H hB hψ hn h)
  rcases ho with ho|ho
  · exact hh hj hc ho
  exact hh hj.transpose (by rw [swap_norm,hc]) ho

theorem link (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (hg : M.G=N.G) (ht : t∈F)
    (hr : Guard M P V f t (N.energyOf Q W) (spinSquare N Q W))
    (hn : Enough n M (jacobi M f t) (deriv (jacobi M f) t) d)
    (h : Jet n (inertiaAt M f) t (inertiaAt N g) t) :
    Reconstruction M N Q W D F f g Eq := by
  have hb := (h.mono (le_trans (by decide : 4≤14) hn.1)).other_contact j.toSite H K ht
  rcases (labels_split g t).mp hb with hc|hc|hc
  · exact j.pair H K (X:=Q) (Y:=W) (Or.inl ⟨rfl,rfl,rfl,rfl⟩) hg hr hn h ht hc
  · exact j.pair H K (X:=labels Q) (Y:=labels W)
      (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩)) hg hr hn h ht hc
  exact j.pair H K (X:=labels (labels Q)) (Y:=labels (labels W))
    (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl⟩)) hg hr hn h ht hc

end FourthBand

end ThreeBody.Space.Tidal.LongRange.Impact
