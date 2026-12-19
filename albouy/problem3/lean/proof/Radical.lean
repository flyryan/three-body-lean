import Line
import Squares

/-!
# All seven nonsquare conditions on a hypersurface

Use the two consecutive relative positions (12) and (23). The third
pair (13) is their sum. At most one independent equation on velocities
is used. Its partial derivatives are denoted by g and h.
-/
namespace Three
noncomputable section
open Polynomial SquareClasses
variable {F : Type*} [Field F]

def Plane (x y u w g h : V F) : Prop :=
  ∀ du dw : V F, g ⋆₃ du + h ⋆₃ dw = 0 →
    ∃ J : Jet F, J.vec x 0 ∧ J.vec y 0 ∧ J.vec u du ∧ J.vec w dw

structure Frame (J : Jet F) (x y u w : V F) : Prop where
  base : x ×₃ y ≠ 0
  orbit : J.vec x u
  second : J.vec y w
  free : J.vec u 0
  other : J.vec w 0
  plane : ∃ g h, Plane x y u w g h

namespace Frame
variable {J : Jet F} {x y u w : V F}

lemma swap (f : Frame J x y u w) : Frame J y x w u := by
  refine ⟨?_,f.second,f.orbit,f.other,f.free,?_⟩
  · intro h
    have e : x ×₃ y = -(y ×₃ x) := by
      funext i
      fin_cases i <;> simp [cross] <;> ring
    exact f.base (by rw [e,h,neg_zero])
  obtain ⟨g,h,T⟩ := f.plane
  refine ⟨h,g,?_⟩
  intro a b eq
  obtain ⟨K,q,r,s,t⟩ := T b a (by rw [add_comm];exact eq)
  exact ⟨K,r,q,t,s⟩

lemma combine (f : Frame J x y u w) : Frame J (x+y) y (u+w) w := by
  refine ⟨?_,J.vadd f.orbit f.second,f.second,?_,f.other,?_⟩
  · have e : (x+y) ×₃ y = x ×₃ y := by
      funext i
      fin_cases i <;> simp [cross] <;> ring
    rw [e]
    exact f.base
  · simpa using J.vadd f.free f.other
  obtain ⟨g,h,T⟩ := f.plane
  refine ⟨g,h-g,?_⟩
  intro a b eq
  rw [sub_dot] at eq
  obtain ⟨K,q,r,s,t⟩ := T (a-b) b (by rw [dot_sub];linear_combination eq)
  exact ⟨K,by simpa using K.vadd q r,r,by simpa using K.vadd s t,t⟩

lemma second_ne (f : Frame J x y u w) : y≠0 := by
  intro e
  apply f.base
  funext i
  fin_cases i <;> simp [e,cross]

lemma sum_ne (f : Frame J x y u w) : y+x≠0 := by
  rw [add_comm]
  exact f.combine.swap.second_ne

lemma left_mem (f : Frame J x y u w) : x ⋆₃ x ∈ J.ratios := by
  rw [←qzero x u]
  exact J.line_ratio (qmem J f.orbit f.free)

variable [CharZero F] [IsAlgClosed F]

lemma forbid (f : Frame J x y u w) (nd : Good x u) (r : F[X])
    (hr : r ∈ J.lines)
    (test : ∀ t, r.eval t=0 → lengthAt y w t=0 ∨ lengthAt (x+y) (u+w) t=0) :
    ¬Sq J.ratios (x ⋆₃ x*r.eval 0) := by
  rintro ⟨z,hz,eq⟩
  obtain ⟨g,h,T⟩ := f.plane
  refine square_obstruction (w:=w) (g:=g) (h:=h) f.base nd f.orbit f.free hr ?_ ?_ hz eq
  · intro t ht
    rcases test t ht with e|e
    · exact ⟨0,fun K => K.zero,by simpa using f.second_ne,by simpa using e⟩
    · exact ⟨1,fun K => K.one,by simpa using f.sum_ne,by simpa [add_comm] using e⟩
  · intro b c hb hc du dw ee
    obtain ⟨K,q,s,p,l⟩ := T du dw ee
    exact ⟨K,q,s,p,l,hb K,hc K⟩

lemma single (f : Frame J x y u w) (nd : Good x u) : ¬Sq J.ratios (x ⋆₃ x) := by
  simpa using f.forbid nd 1 J.lines.one_mem (by simp)

lemma pair (f : Frame J x y u w) (nd : Good x u) : ¬Sq J.ratios (y ⋆₃ y*(x ⋆₃ x)) := by
  rw [mul_comm,←qzero y w]
  exact f.forbid nd _ (qmem J f.second f.other) (fun t e => Or.inl ((qeval y w t).symm.trans e))

lemma outer (f : Frame J x y u w) (nd : Good x u) :
    ¬Sq J.ratios ((x+y) ⋆₃ (x+y)*(x ⋆₃ x)) := by
  rw [mul_comm,←qzero (x+y) (u+w)]
  exact f.forbid nd _ (qmem J f.combine.orbit f.combine.free)
    (fun t e => Or.inr ((qeval _ _ t).symm.trans e))

lemma triple (f : Frame J x y u w) (nd : Good x u) :
    ¬Sq J.ratios ((x+y) ⋆₃ (x+y)*(y ⋆₃ y)*(x ⋆₃ x)) := by
  rw [mul_comm _ (x ⋆₃ x),←qzero (x+y) (u+w),←qzero y w,←eval_mul]
  apply f.forbid nd _ (J.lines.mul_mem (qmem J f.combine.orbit f.combine.free)
    (qmem J f.second f.other))
  intro t ht
  rw [eval_mul,qeval,qeval] at ht
  exact (mul_eq_zero.mp ht).symm
end Frame

/-- All nonempty products. This is also used away from hypersurfaces. -/
structure Seven {A : Type*} [CommRing A] (B : Subring A) (a b c : A) : Prop where
  ma : a ∈ B
  mb : b ∈ B
  mc : c ∈ B
  na : ¬ Sq B a
  nb : ¬ Sq B b
  nc : ¬ Sq B c
  ba : ¬ Sq B (b*a)
  ca : ¬ Sq B (c*a)
  cb : ¬ Sq B (c*b)
  cba : ¬ Sq B (c*b*a)

theorem seven_on_frame [CharZero F] [IsAlgClosed F] {J : Jet F} {x y u w : V F}
    (f : Frame J x y u w) (nx : Good x u) (ny : Good y w) (nz : Good (x+y) (u+w)) :
    Seven J.ratios (x ⋆₃ x) (y ⋆₃ y) ((x+y) ⋆₃ (x+y)) := by
  refine ⟨f.left_mem,f.swap.left_mem,f.combine.left_mem,
    f.single nx,f.swap.single ny,f.combine.single nz,f.pair nx,
    f.outer nx,?_,f.triple nx⟩
  simpa only [add_comm y x] using f.swap.outer ny

#print axioms seven_on_frame
end
end Three
