module

public import ThreeBody.SpatialAxialMeasure

/-! # One axial encounter fixes the limiting position, velocity and ray -/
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
open Flyout (left right innerMass)
open BoundedPair (binding)

open Congruence.Transpose (swap)
open ThreeBody.Relabel (reverse)

namespace AxialEvent
variable (j : AxialEvent M P V D f s d)
include j

lemma off : ¬Nodal (jacobi M f s) d := by
  intro hn
  have he := axial_projection j.radius_pos j.unit j.axis
  rw [j.unit,one_pow,mul_one] at he
  unfold Nodal at hn
  linarith only [he,hn,pow_pos j.radius_pos 2]

lemma aligned (k : Sight M (M.energyOf Q W) F g t w)
    (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (mt : Eight (inertiaAt M f) s (inertiaAt M g) t) :
    Resolved M D F f g s t := by
  obtain ⟨_,he,_,ha⟩ := j.mass_list k H K mt rfl
  have hc := complete K
  rw [he] at k hc
  have hg := (mt.seven.fixed j.toSight k).1
  by_cases hm : M.m₂=M.m₃
  · rcases hg.line j.radius_pos j.unit k.unit j.axis ha with hl|hl
    · exact Or.inl (j.concurrent k (complete H) hc hl)
    exact Or.inr ⟨hm,j.swapped k (complete H) hc hl hm⟩
  exact Or.inl (j.concurrent k (complete H) hc
    (hg.axial j.radius_pos j.unit k.unit j.axis (mt.projection j.toSight k hm j.off)))

lemma compare_pair (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    {L : Masses} {X Y : Triple3} {v : ℝ → Triple3}
    (hl : Cycled N Q W g L X Y v) (hg : M.G=L.G)
    (mt : Eight (inertiaAt M f) s (inertiaAt N g) t)
    (ht : t∈F) (hc : lengthAt v t=0) :
    Reconstruction M N Q W D F f g (fun a b => a=s ∧ b=t) := by
  have hj : Renamed N Q W g L X Y v := Or.inl hl
  have hL := hl.maximal K
  obtain ⟨w,k⟩ := (Site.mk hL.flight ht hc).sight
  have hh {B : Masses} {U R : Triple3} {u : ℝ → Triple3} (hr : Renamed N Q W g B U R u)
      (hu : lengthAt u t=0) (he : M=B) :
      Reconstruction M N Q W D F f g (fun a b => a=s ∧ b=t) := by
    subst B
    have hB := hr.maximal K
    obtain ⟨w',k'⟩ := (Site.mk hB.flight ht hu).sight
    rw [hr.inertia] at mt
    exact hr.reconstruct K (s:=s) (t:=t) ⟨rfl,rfl⟩ (j.aligned k' H hB mt)
  rw [hj.inertia] at mt
  rcases (j.mass_list k H hL mt hg).1 with h|h
  · exact hh hj hc h
  exact hh hj.transpose (by rw [swap_norm,hc]) h

theorem link (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (hg : M.G=N.G) (ht : t∈F)
    (mt : Eight (inertiaAt M f) s (inertiaAt N g) t) :
    Reconstruction M N Q W D F f g (fun a b => a=s ∧ b=t) := by
  rcases (labels_split g t).mp (packet_hit H K j.here ht j.zero mt.seven) with h|h|h
  · exact j.compare_pair H K (X:=Q) (Y:=W) (Or.inl ⟨rfl,rfl,rfl,rfl⟩) hg mt ht h
  · exact j.compare_pair H K (X:=labels Q) (Y:=labels W)
      (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩)) hg mt ht h
  exact j.compare_pair H K (X:=labels (labels Q)) (Y:=labels (labels W))
    (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl⟩)) hg mt ht h

end AxialEvent

end ThreeBody.Space.Tidal.LongRange.Impact
