import UmbilicMeet

/-! With the Newtonian powers, a surface admitting a moving side
cannot be a sphere or a plane away from the origin. -/
namespace Three.Umbilic
noncomputable section
open Pole

variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {c : ℝ →+* E} {m : Model E} {i : I} {D F Z : E → E} {a n w : V E}
  {b : E}

theorem Slice.paired (v : Slice c m D a) (g : m.Geometry c) (p : m.Positive)
    {A B} (r : D A=0) (s : D B=0) (t : m.Balance a A B)
    (k : D (m.r i)≠0) (y : m.gap a i≠0) :
    ∃ j, j≠i ∧ a ⋆₃ m.x=m.ρ*(a ⋆₃ outer (m.p i) (m.p j)) ∧ a 2=0 := by
  obtain ⟨R,Q,u⟩ := v.site g p k
  obtain ⟨j,h,e⟩ := u.pole v g p r s t y
  exact ⟨j,h,u.common v g p h e⟩

lemma Slice.intercept (v : Slice c m D a) (g : m.Geometry c) (p : m.Positive)
    {A B} (r : D A=0) (s : D B=0) (t : m.Balance a A B) (y : Fixed c a) :
    ∃ l, Rigid c l ∧ a ⋆₃ m.x=m.ρ*l := by
  have e : ∃ i, D (m.r i)≠0 := by
    rcases v.moves_one g p (i:=0) (j:=1) (by decide) with k|k
    · exact ⟨_,k⟩
    exact ⟨_,k⟩
  obtain ⟨i,k⟩ := e
  by_cases h : m.gap a i=0
  · exact ⟨_,fun _ d => applied d.law (y _ d) (g.lp i _ d),sub_eq_zero.mp h⟩
  obtain ⟨j,_,w,_⟩ := v.paired g p r s t k h
  exact ⟨_,fun _ d => applied d.law (y _ d)
    (fixed_outer d.law (g.lp i _ d) (g.lp j _ d)),w⟩

lemma Affine.origin (u : Affine c m.x n a b) (g : m.Geometry c) (d : Delta c F)
    (r : F m.ρ≠0) {l} (s : Rigid c l) (e : a ⋆₃ m.x=m.ρ*l) :
    b=0 ∧ a ⋆₃ m.x=0 ∧ n=a := by
  have z := u.slope d
  rw [e,prodD d.law,s _ d,g.radius d.law,mul_zero,add_zero] at z
  have k : l= -(b*m.ρ) := by
    apply mul_left_cancel₀ r
    rw [z];ring
  have t := congrArg F k
  rw [s _ d,d.law.neg,prodD d.law,u.factor _ d,zero_mul,zero_add,eq_comm,neg_eq_zero] at t
  have y := (mul_eq_zero.mp t).resolve_right r
  exact ⟨y,by rw [e,k,y,zero_mul,neg_zero,mul_zero],by rw [u.normal,y,zero_smul,add_zero]⟩

namespace Model.Geometry
theorem origin (g : m.Geometry c) (p : m.Positive) (f : m.Motion c F)
    (s : Sheet c F Z m.x m.v w n) (u : Affine c m.x n a b) (v : Slice c m D a) :
    b=0 ∧ a ⋆₃ m.x=0 ∧ n=a := by
  obtain ⟨A,B,r,k,t⟩ := g.balance p f s u v
  obtain ⟨l,h,e⟩ := v.intercept g p r k t u.vector
  exact u.origin g f.time (g.size_moves p f s) h e
end Model.Geometry

#print axioms Model.Geometry.origin
end
end Three.Umbilic
