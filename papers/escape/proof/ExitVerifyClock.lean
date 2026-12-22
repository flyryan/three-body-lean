import ExitVerifyField

/-! Arbitrary coefficient extensions and invariant primitives. -/
namespace Three.ExitVerify
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates ExitLift ExitAlphabet ExitPulse ExitRate ExitFour
variable {ι : Type} [Fintype ι] {p : ι → Expr} {l : Edge} {a b : Edge→ℝ}

variable {E : Type} [Field E] [CharZero E] {s x : E} {D : E → E}
  {r : Edge → E} {k : ℝ →+* E}
   {z : ι → E}


lemma closed [IsAlgClosed E] (clock : Clock k D s)
    (q : Roots k s r a b) (u : same a b r)
    (rank : certificate a b p) (c : ι → E) (m₀ : ∀ e,D (c e)=0)
    (eq : D x=∑ e,c e*run k s r a (p e))
    (fix : rigid D s x) : ∀ e,c e=0 := by
  let K:=LineFlex.constants clock.law
  have : IsAlgClosed K:=LineGaps.closed clock.law
  let j : ℝ →+* K:=k.codRestrict K clock.real
  let v : ι → K:=fun e=>⟨c e,m₀ e⟩
  obtain ⟨i,m⟩:=LinePlaces.variable_map (i:=K.subtype) clock.law clock.step (fun a=>a.property)
  have alg : AlgebraicOver i.fieldRange.subtype x := by
    by_contra h
    obtain ⟨W,d,y,f⟩:=LineKinetic.vary h
    have g (e : K) : W (K.subtype e)=0:=y ⟨_,⟨_,m.base e⟩⟩
    exact one_ne_zero (f.symm.trans
      (fix W ⟨d,fun w n=>g ⟨w,n⟩,y ⟨_,⟨_,m.var⟩⟩⟩))
  intro e
  have h:=field (k:=j) m clock.law clock.step (fun a=>a.property) q u rank v eq alg e
  exact (congrArg K.subtype h).trans (map_zero _)

theorem detects (clock : Clock k D s)
    (q : Roots k s r a b) (u : same a b r)
    (rank : certificate a b p) (c : ι → E) (m₀ : ∀ e,D (c e)=0)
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
    (closed ck q' u' rank (i ∘ c) const h (ExitDetect.fixed i d fix) e)

theorem separate (clock : Clock k D s)
    (q : Roots k s r a b) (u : same a b r)
    (rank : certificate a b p) (f : ∀ e,D (z e)=run k s r a (p e)) :
    ExitRows.separates D s z := by
  intro c h x
  refine detects clock q u rank c h ?_ x
  rw [ExitRows.total clock.law]
  simp only [prodD clock.law,h,zero_mul,zero_add,f]

theorem injective (clock : Clock k D s)
    (q : Roots k s r a b) (u : same a b r)
    (rank : certificate a b p) (f : ∀ e,D (z e)=run k s r a (p e)) :
    Function.Injective (ExitPrimitive.read k s z) := by
  apply ExitPrimitive.injective clock _ (separate clock q u rank f)
  intro e
  rw [f]
  exact run_fixed clock q _

end
end Three.ExitVerify
