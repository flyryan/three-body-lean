module

public import ThreeBody.FlyCollision

/-! # The excluded initial coordinates cover a collision at any past or future instant -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

def Complete (z : ℝ → Phase) := ∀ t : ℝ, z t ∈ domain ∧ HasDerivAt z (field (z t)) t

namespace Complete
variable {z : ℝ → Phase} (H : Complete z)
include H

lemma valid (t : ℝ) : z t ∈ domain := (H t).1
lemma deriv (t : ℝ) : HasDerivAt z (field (z t)) t := (H t).2

lemma shift (a T : ℝ) : Run (fun t => z (a+t)) T := by
  intro t _
  refine ⟨H.valid (a+t),?_⟩
  have hd := (H.deriv (a+t)).scomp t ((hasDerivAt_id' t).const_add a)
  simpa only [Function.comp_def,one_smul] using hd

lemma back (a T : ℝ) : FlowPiece (-field) (· ∈ domain) T (fun t => z (a-t)) := by
  intro t _
  refine ⟨H.valid (a-t),?_⟩
  have hd := (H.deriv (a-t)).scomp t ((hasDerivAt_id' t).const_sub a)
  simpa only [Function.comp_def,neg_one_smul,Pi.neg_apply] using hd

theorem conserved (t : ℝ) :
    defect (z t) = defect (z 0) ∧ spin (z t) = spin (z 0) ∧ energy (z t) = energy (z 0) := by
  rcases le_total 0 t with ht|ht
  · have G : Run z t := fun s _ => H s
    have hm := right_mem_Icc.mpr ht
    exact ⟨G.defect_eq hm,G.spin_eq hm,G.energy_eq hm⟩
  have G := H.shift t (-t)
  have hm := right_mem_Icc.mpr (neg_nonneg.mpr ht)
  simpa only [add_neg_cancel,add_zero] using
    And.intro (G.defect_eq hm).symm (And.intro (G.spin_eq hm).symm (G.energy_eq hm).symm)

theorem safe (hd : defect (z 0) = 1) (hs : spin (z 0) = 0)
    (he : project (z 0) ∈ avoided) (t : ℝ) : 0 < length (z t) := by
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro hu
  have hc := H.conserved t
  obtain ⟨p,hp⟩ := meets_slice (H.valid t) (hc.1.trans hd) (hc.2.1.trans hs) hu
  apply he
  rcases le_total 0 t with ht|ht
  · exact Or.inr ⟨p,t,_,ht,by simpa using hp,H.back t t,by simp⟩
  exact Or.inl ⟨p,-t,_,neg_nonneg.mpr ht,by simpa using hp,H.shift t (-t),by simp⟩

end Complete

end ThreeBody.Release.Escape.Lift
