module

public import ThreeBody.SpatialImprintLine

/-! # One seven-number reading and a competing motion of unknown masses -/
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

lemma single_order (hr : Rigid (inertiaAt M f) s M (M.energyOf P V) h (spinSquare M P V) a)
    (k : Sight N (N.energyOf Q W) F g t w) (K : MaximalFlight N Q W F g)
    (hg : M.G=N.G) (mt : Matches (inertiaAt M f) s (inertiaAt N g) t) :
    M=N ∧ N.energyOf Q W=M.energyOf P V ∧ spinSquare N Q W=spinSquare M P V ∧
    a=aspect (jacobi N g t) w := by
  obtain ⟨_,he,hs,hl,ha⟩ := hr.inverse (mt.symm.fingerprint (k.fingerprint K))
    (sq_nonneg _) (r:=1) ⟨one_pos,by simp [hg]⟩
  refine ⟨?_,he,hs,ha⟩
  rcases order_pair (same_scale.mp hl) hg with h₀|h₀
  · exact h₀
  rw [←symmetric_eq hr.twins,h₀]
  rfl

theorem single_aligned (j : Sight M (M.energyOf P V) D f s d)
    (k : Sight M (M.energyOf Q W) F g t w)
    (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (hr : Rigid (inertiaAt M f) s M (M.energyOf P V) h (spinSquare M P V) a)
    (hz : spinSquare M P V=0 ∨ a=2)
    (mt : Matches (inertiaAt M f) s (inertiaAt M g) t) :
    Resolved M D F f g s t := by
  obtain ⟨_,_,_,_,hx⟩ := hr.inverse (j.fingerprint H)
    (sq_nonneg _) (r:=1) ⟨one_pos,by simp⟩
  obtain ⟨_,he,hs,hy⟩ := single_order hr k K rfl mt
  have hg := j.seven_gram k H K mt hs (hx.symm.trans hy) (hz.imp_right (hx.symm.trans ·))
  have hK := complete K
  rw [he] at k hK
  rcases hg with hg|hg
  · exact Or.inl (j.concurrent k (complete H) hK hg)
  exact Or.inr ⟨hr.twins,j.swapped k (complete H) hK hg hr.twins⟩

/-- The second clock may give the contact a different date. -/
theorem single_link (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (hr : Rigid (inertiaAt M f) s M (M.energyOf P V) h (spinSquare M P V) a)
    (hz : spinSquare M P V=0 ∨ a=2) (hg : M.G=N.G)
    (hs : s∈D) (hc : lengthAt f s=0) (ht : t∈F)
    (mt : Matches (inertiaAt M f) s (inertiaAt N g) t) :
    Reconstruction M N Q W D F f g (fun u v => u=s ∧ v=t) := by
  obtain ⟨d,j⟩ := (Site.mk H.flight hs hc).sight
  have hv {B : Masses} {X Y : Triple3} {u : ℝ → Triple3}
      (l : Cycled N Q W g B X Y u) (h₀ : M.G=B.G)
      (h₁ : Matches (inertiaAt M f) s (inertiaAt B u) t) (h₂ : lengthAt u t=0) :
      Reconstruction M N Q W D F f g (fun r p => r=s ∧ p=t) := by
    have L := l.maximal K
    obtain ⟨w,k⟩ := (Site.mk L.flight ht h₂).sight
    obtain rfl := (single_order hr k L h₀ h₁).1
    have hl : Renamed N Q W g M X Y u := Or.inl l
    exact hl.reconstruct K (s:=s) (t:=t) ⟨rfl,rfl⟩ (single_aligned j k H L hr hz h₁)
  rcases (labels_split g t).mp (packet_hit H K hs ht hc mt) with h₀|h₀|h₀
  · exact hv (X:=Q) (Y:=W) (Or.inl ⟨rfl,rfl,rfl,rfl⟩) hg mt h₀
  · exact hv (X:=labels Q) (Y:=labels W) (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩)) hg mt.cycle h₀
  exact hv (X:=labels (labels Q)) (Y:=labels (labels W))
    (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl⟩)) hg mt.cycle.cycle h₀

end ThreeBody.Space.Tidal.LongRange.Impact
