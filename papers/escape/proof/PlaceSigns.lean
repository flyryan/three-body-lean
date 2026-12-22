import PlaceLinear

/-! When both signs of a nonzero component occur, only its square has to specialize. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E F G : Type} [Field E] [Field F] [Field G]
  {c : ℝ →+* E} {g : ℝ →+* F} {b : ℝ →+* G}
  {x u : E} {y v : F}


variable {k : Link c g} {p p' a a' : E} {q d : F}

def Signs (k : Link c g) (x : E) (y : F) (p p' : E) (q : F) :=
  ∃ r s t u, k.rel r t ∧ k.rel s u ∧ p=r+x*s ∧ p'=r+(-x)*s ∧ q=t+y*u

namespace Signs

lemma fixed (a : k.rel u v) : Signs k x y u u v :=
  ⟨_,_,_,_,a,k.zero,by ring,by ring,by ring⟩

lemma root (k : Link c g) (x : E) (y : F) : Signs k x y x (-x) y :=
  ⟨_,_,_,_,k.zero,k.one,by ring,by ring,by ring⟩

lemma add (h : Signs k x y p p' q) (e : Signs k x y a a' d) :
    Signs k x y (p+a) (p'+a') (q+d) := by
  obtain ⟨_,_,_,_,l,r,rfl,rfl,rfl⟩ := h
  obtain ⟨_,_,_,_,f,w,rfl,rfl,rfl⟩ := e
  exact ⟨_,_,_,_,k.plus l f,k.plus r w,by ring,by ring,by ring⟩

lemma mul (z : k.rel (x*x) (y*y)) (h : Signs k x y p p' q) (e : Signs k x y a a' d) :
    Signs k x y (p*a) (p'*a') (q*d) := by
  obtain ⟨_,_,_,_,l,r,rfl,rfl,rfl⟩ := h
  obtain ⟨_,_,_,_,f,w,rfl,rfl,rfl⟩ := e
  exact ⟨_,_,_,_,k.plus (k.times l f) (k.times z (k.times r w)),
    k.plus (k.times l w) (k.times r f),by ring,by ring,by ring⟩

lemma zero [CharZero E] (n : x≠0) (h : Signs k x y p p' q) (e : p=0) (l : p'=0) : q=0 := by
  obtain ⟨t,w,_,_,a,b,rfl,rfl,rfl⟩ := h
  have i : w=0 := by
    apply (mul_eq_zero.mp (show (2*x)*w=0 by linear_combination e-l)).resolve_left
    exact mul_ne_zero two_ne_zero n
  rw [i,mul_zero,add_zero] at e
  rw [k.vanish a e,k.vanish b i,mul_zero,zero_add]
end Signs

end
end Three.Place
