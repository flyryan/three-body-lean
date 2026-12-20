import PoleFlatPlane
import PoleFlatRestrict

/-! The cycle stays in the prescribed plane because it preserves the nonzero inner angular vector. -/
namespace Three.PoleFlat
noncomputable section
open Filter Topology PoleClock PoleEllipse PoleChart
open RealPhase.Data
variable {p : Site} {z : State} {w : Space} {l x : V ℝ}


theorem plane_of_spin (k : biv z ≠ 0) (d : l ×₃ biv z = 0) : Plane l z := by
  obtain ⟨r,j⟩ := Restriction.tilt_real k
    (show biv z ×₃ l = 0 by rw [cross_flip,d,neg_zero])
  have h (a b : V ℝ) : (a ×₃ b) ⋆₃ a = 0 := by
    rw [dot_comm,dot_cycle,cross_self,dot_comm,dot_zero]
  have i (a b : V ℝ) : (a ×₃ b) ⋆₃ b = 0 := by
    rw [cycle_dot,cross_self,dot_comm,dot_zero]
  subst l
  exact ⟨by rw [mul_dot,biv,h,mul_zero],by rw [mul_dot,biv,i,mul_zero]⟩

theorem Plane.line (b : Plane l w.2) (j : l ×₃ p.L = 0) (t : ℝ) :
    l ⋆₃ p.leg t w = 0 := by
  rw [Site.leg,dot_add,b.ray j,dot_mul,b.1,mul_zero,add_zero]

theorem Plane.tide (b : Plane l w.2) (j : l ×₃ p.L = 0) :
    l ⋆₃ p.tide w = 0 := by
  rw [Site.tide,dot_sub,dot_mul,dot_mul,b.line j,b.line j,mul_zero,mul_zero,sub_zero]

theorem cut (a : PlaneGap.compatible l p.L) : Cut p.field (shift l) where
  idem := fun z => fixed (image a.1 z)
  fixed := by
    intro z u
    have h := (image_iff a.1).mp u
    apply fixed
    refine ⟨h.2,?_⟩
    change l ⋆₃ ((-p.κ / len z.1^3) • z.1) = 0
    rw [dot_mul,h.1,mul_zero]
  source := by
    intro w u
    exact fixed ⟨dot_zero l,((image_iff a.1).mp u).tide (w:=w) a.2⟩
  orbit := by
    intro z k e
    change z ∈ p.O at k
    have s : energy p.κ z < 0 := neg_of_mul_neg_right k.2.2.1 p.μ_pos.le
    obtain ⟨c,t⟩ := cycle z p.κ_pos k.1 s (fun _ u => (Site.stable k u).2.2)
    refine ⟨c,fun y => ⟨fixed (plane_of_spin ?_ ?_), Site.conserved k (t y)⟩⟩
    · rw [(t y).angle]
      exact k.1
    · rw [(t y).angle]
      exact ((image_iff a.1).mp e).parallel

end
end Three.PoleFlat
