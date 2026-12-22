import ExitDetectClosed

/-! Invariance survives extension of the coefficient field. -/
namespace Three.ExitDetect
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitRate ExitAlphabet ExitLift ExitFour
variable {E : Type} [Field E] [CharZero E] {s x : E} {D : E → E}
  {a b : Edge → ℝ} {r : Edge → E} {k : ℝ →+* E}
  {l : Edge} {ι : Type} [Fintype ι] {p : ι → Expr} {z : ι → E}


omit [CharZero E] in
lemma fixed {T : Type} [Field T] (f : E →+* T) {H : T → T}
    (d : ∀ z,H (f z)=f (D z)) (h : rigid D s x) : rigid H (f s) (f x) := by
  intro W w
  by_contra n
  obtain ⟨V,g,b,y⟩:=LineZero.restrict f w.1 n
  refine one_ne_zero (y.symm.trans (h V ⟨g,fun a l=>b _ (w.2.1 _ ?_),b _ w.2.2⟩))
  rw [d,l,map_zero]

theorem detects (clock : Clock k D s)
    (q : Roots k s r a b) (o : isolated l a) (u : same a b r)
    (rank : spans l p) (c : ι → E) (m₀ : ∀ e,D (c e)=0)
    (eq : D x=∑ e,c e*run k s r a (p e))
    (fix : rigid D s x) : ∀ e,c e=0 := by
  let i:=algebraMap E (AlgebraicClosure E)
  obtain ⟨T,m,w⟩:=extend_rule i.injective (clock.law.post i)
  have d : ∀ z,T (i z)=i (D z):=w
  have ck : Clock (i.comp k) T (i s):=
    ⟨m,by rw [d,clock.step,map_one],by intro a;rw [RingHom.comp_apply,d,clock.real,map_zero]⟩
  obtain ⟨q',u'⟩:=push (i:=RingHom.id E) (k:=k) i (i':=i) rfl rfl rfl q u
  have const : ∀ e,T ((i ∘ c) e)=0:=by intro e;rw [Function.comp_apply,d,m₀,map_zero]
  have h : T (i x)=∑ e,(i ∘ c) e*run (i.comp k) (i s) (i ∘ r) a (p e) := by
    rw [d,eq]
    simp only [map_sum,map_mul,transport,Function.comp_apply]
  intro e
  exact (map_eq_zero_iff _ i.injective).mp
    (closed ck q' o u' rank (i ∘ c) const h (fixed i d fix) e)

end
end Three.ExitDetect
