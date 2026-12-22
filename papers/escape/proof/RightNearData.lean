import RightRowsFinal

/-! Rational coefficients with errors divisible by a prescribed parameter. -/
namespace Three.RightNear
noncomputable section
open Three RatioLocal 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {α β γ δ θ σ η ρ : E} {A B C J L R S T U W Z : E} {n o : E}


structure Step (G : Clock D s) (H : E → E) (R : E) : Prop where
  law : Law H
  small : at0 G R 0
  speed : ∃ n, D n=0 ∧ H R=n*R
  shift : ∃ ξ, at0 G ξ 1 ∧ ∀ x,H x=ξ*D x

structure Near (G : Clock D s) (R x a : E) : Prop where
  fixed : D a=0
  value : at0 G x a
  remainder : ∃ f b,at0 G f b ∧ x=a+R*f

lemma Near.const (G : Clock D s) (R : E) (v : D a=0) : Near G R a a :=
  ⟨v,at0.const G v,0,0,at0.const G G.law.zero,by ring⟩

lemma Near.one (G : Clock D s) (R : E) : Near G R 1 1:=Near.const G R G.law.one

lemma Near.zero (G : Clock D s) (R : E) : Near G R 0 0:=Near.const G R G.law.zero

lemma Step.cut (o : Step G H R) (f : at0 G x a) : Near G R (R*x) 0 :=
  ⟨G.law.zero,by simpa only [zero_mul] using o.small.mul f,x,a,f,by ring⟩

lemma Near.add (l : Near G R x a) (r : Near G R y b) : Near G R (x+y) (a+b) := by
  obtain ⟨i,j,w,v⟩:=l.remainder
  obtain ⟨k,p,g,e⟩:=r.remainder
  refine ⟨?_,l.value.add r.value,_,_,w.add g,?_⟩
  · rw [G.law.add,l.fixed,r.fixed,zero_add]
  rw [v,e]
  ring

lemma Near.sub (l : Near G R x a) (r : Near G R y b) : Near G R (x-y) (a-b) := by
  obtain ⟨i,j,w,v⟩:=l.remainder
  obtain ⟨k,p,g,e⟩:=r.remainder
  refine ⟨?_,l.value.sub r.value,_,_,w.sub g,?_⟩
  · rw [G.law.sub,l.fixed,r.fixed,sub_zero]
  rw [v,e]
  ring

lemma Near.neg (l : Near G R x a) : Near G R (-x) (-a) := by
  simpa only [zero_sub] using (Near.zero G R).sub l

end
end Three.RightNear
