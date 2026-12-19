module

public import Tack.Corner

@[expose] public section
noncomputable section
namespace Tack
open Set Filter Topology Polynomial

open Four Horizon
open scoped Matrix Classical
variable {m X Y Z : Label → ℝ} {a b c d i j : Label} {g h : ℝ}

lemma nonempty_edge (D : Diagram m X Y) (z : Y a=0) :
    ∃ i j g,Y i=0 ∧ Edge X Y g i j ∧ 0<g := by
  have t : ∃ i j,Y i=0 ∧ Y j≠0 ∧ X i≠X j := by
    by_contra! h
    obtain ⟨i,j,e⟩ := D.varied
    have u : ∃ b,Y b≠0 := by
      by_cases r : Y i=0
      · exact ⟨j,fun k=>e (r.trans k.symm)⟩
      exact ⟨i,r⟩
    obtain ⟨b,n⟩ := u
    have g (l : Label) : X l=X a := by
      by_cases y : Y l=0
      · exact (h l b y n).trans (h a b z n).symm
      exact (h a l z y).symm
    apply D.wide 0
    intro l m
    rw [g l, g m, sub_self, zero_mul]
  obtain ⟨i,j,v,w,u⟩ := t
  have s : Y i≠Y j := fun e=>w (e.symm.trans v)
  exact ⟨i,j,_,v,⟨s,rfl⟩,div_pos (abs_pos.mpr (sub_ne_zero.mpr u))
    (abs_pos.mpr (sub_ne_zero.mpr s))⟩

lemma axis (D : Diagram m X Y) (z : Y a=0) (e : Edge X Y g a b) (p : 0<g) :
    ∀ c,Y c≠0 → X b=X c ∧ |Y b|=|Y c| := by
  obtain ⟨A,r⟩ := D.pair _ ⟨_,_,e⟩ p
  have h (u : Label) (q : Edge X Y g a u) : A a=(X u-X a)/span X Y a u^5 := by
    have h := r a u (fun t=>q.1 (congrArg Y t))
    rw [z,zero_mul,add_zero,mark,ite_eq_left q,z,sub_zero,mul_div_right_comm] at h
    exact mul_right_cancel₀ (fun t=>q.1 (z.trans t.symm)) h
  have f : A a≠0 := by
    rw [h b e]
    exact div_ne_zero (sub_ne_zero.mpr (e.ne p).symm) (pow_ne_zero _ e.span_pos.ne')
  intro c t
  have l : Edge X Y g a c := by
    by_contra k
    have h := r a c (by rintro rfl;contradiction)
    rw [z,zero_mul,add_zero,mark,ite_eq_right k] at h
    exact mul_ne_zero f t h
  exact unique_length e l z p ((h _ e).symm.trans (h _ l))

end Tack
