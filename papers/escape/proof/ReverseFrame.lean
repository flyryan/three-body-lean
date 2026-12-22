import ReverseMeet

/-! Free-motion square classes on the kinetic cone. Positions vary
subject to one linear condition with velocity held fixed. -/
namespace Three
noncomputable section
open Polynomial SquareClasses
variable {F : Type} [Field F]

structure PositionFrame (J : Jet F) (x y u w : V F) : Prop where
  base : x ×₃ y ≠ 0
  orbit : J.vec x u
  second : J.vec y w
  free : J.vec u 0
  other : J.vec w 0
  plane : ∃ g h, Plane u w x y g h

namespace PositionFrame
variable {J : Jet F} {x y u w : V F}

lemma swap (f : PositionFrame J x y u w) : PositionFrame J y x w u := by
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

lemma combine (f : PositionFrame J x y u w) : PositionFrame J (x+y) y (u+w) w := by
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

lemma left_mem (f : PositionFrame J x y u w) : x ⋆₃ x ∈ J.ratios := by
  rw [←qzero x u]
  exact J.line_ratio (qmem J f.orbit f.free)

variable [CharZero F] [IsAlgClosed F]

lemma single (f : PositionFrame J x y u w) (nd : Good x u) : ¬Sq J.ratios (x ⋆₃ x) := by
  rintro ⟨z,hz,eq⟩
  obtain ⟨g,h,T⟩ := f.plane
  exact reverse_obstruction (r:=1) nd f.orbit f.free J.lines.one_mem
    (by simp) T hz (by simpa using eq)

lemma forbid (f : PositionFrame J x y u w) (nd : Good x u) (a : w≠0) (b : u+w≠0) (r : F[X])
    (hr : r ∈ J.lines)
    (test : ∀ t, r.eval t=0 → lengthAt y w t=0 ∨ lengthAt (x+y) (u+w) t=0) :
    ¬Sq J.ratios (x ⋆₃ x*r.eval 0) := by
  rintro ⟨z,hz,eq⟩
  obtain ⟨g,h,T⟩ := f.plane
  refine reverse_obstruction nd f.orbit f.free hr ?_ T hz eq
  intro t ht
  rcases test t ht with e|e
  · exact ⟨0,fun K => K.zero,by simpa using a,by simpa using e⟩
  · exact ⟨1,fun K => K.one,by simpa [add_comm] using b,by simpa [add_comm] using e⟩

lemma pair (f : PositionFrame J x y u w) (nd : Good x u) (a : w≠0) (b : u+w≠0) : ¬Sq J.ratios (y ⋆₃ y*(x ⋆₃ x)) := by
  rw [mul_comm,←qzero y w]
  exact f.forbid nd a b _ (qmem J f.second f.other) (fun t e => Or.inl ((qeval y w t).symm.trans e))

lemma outer (f : PositionFrame J x y u w) (nd : Good x u) (a : w≠0) (b : u+w≠0) :
    ¬Sq J.ratios ((x+y) ⋆₃ (x+y)*(x ⋆₃ x)) := by
  rw [mul_comm,←qzero (x+y) (u+w)]
  exact f.forbid nd a b _ (qmem J f.combine.orbit f.combine.free)
    (fun t e => Or.inr ((qeval _ _ t).symm.trans e))

lemma triple (f : PositionFrame J x y u w) (nd : Good x u) (a : w≠0) (b : u+w≠0) :
    ¬Sq J.ratios ((x+y) ⋆₃ (x+y)*(y ⋆₃ y)*(x ⋆₃ x)) := by
  rw [mul_comm _ (x ⋆₃ x),←qzero (x+y) (u+w),←qzero y w,←eval_mul]
  apply f.forbid nd a b _ (J.lines.mul_mem (qmem J f.combine.orbit f.combine.free)
    (qmem J f.second f.other))
  intro t ht
  rw [eval_mul,qeval,qeval] at ht
  exact (mul_eq_zero.mp ht).symm
end PositionFrame

theorem seven_on_positions [CharZero F] [IsAlgClosed F] {J : Jet F} {x y u w : V F}
    (f : PositionFrame J x y u w) (nx : Good x u) (ny : Good y w) (nz : Good (x+y) (u+w)) :
    Seven J.ratios (x ⋆₃ x) (y ⋆₃ y) ((x+y) ⋆₃ (x+y)) := by
  have nv (q : V F) (l : q ⋆₃ q≠0) : q≠0 := by
    intro h;rw [h,zero_dot] at l;exact l rfl
  have a := nv _ ny.2.1
  have b := nv _ nz.2.1
  refine ⟨f.left_mem,f.swap.left_mem,f.combine.left_mem,
    f.single nx,f.swap.single ny,f.combine.single nz,f.pair nx a b,
    f.outer nx a b,?_,f.triple nx a b⟩
  simpa only [add_comm y x] using f.swap.outer ny (nv _ nx.2.1) (by rwa [add_comm])

#print axioms seven_on_positions
end
end Three
