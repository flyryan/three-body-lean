import ExitForceRestrict

/-! A criterion using only the normalized free lengths and the parallel component. -/
namespace Three.ExitForce
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitFlip
variable {E : Type} [Field E] [CharZero E] {s x y z r : E} {D : E → E} {k : ℝ →+* E}
  {a b c d e f g h l n u v : ℝ}


/-- Three scalar components divided by the corresponding length cubes.
Only the first term must have a nonzero coefficient of the independent variable. -/
structure Forces (k : ℝ →+* E) (D : E → E) (s r x y z : E)
    (a b c d e f g h l n u v : ℝ) : Prop where
  positive : 0 < b
  left : a≠c ∨ b≠d
  right : a≠e ∨ b≠f
  parallel : g≠0
  lengths : r≠0 ∧ x≠0 ∧ y≠0
  first : r^2=normSq s (k a) (k b)
  second : x^2=normSq s (k c) (k d)
  third : y^2=normSq s (k e) (k f)
  force : D (D z) = term s r (k g) (k h) + term s x (k l) (k n) + term s y (k u) (k v)

omit [CharZero E] in
lemma Forces.mapped {L : Type} [Field L] {T : L → L}
    (p : Forces k D s r x y z a b c d e f g h l n u v)
    (i : E →+* L) (t : ∀ z,T (i z)=i (D z)) :
    Forces (i.comp k) T (i s) (i r) (i x) (i y) (i z) a b c d e f g h l n u v := by
  refine ⟨p.positive,p.left,p.right,p.parallel,
    ⟨(map_ne_zero i).mpr p.lengths.1,(map_ne_zero i).mpr p.lengths.2.1,
      (map_ne_zero i).mpr p.lengths.2.2⟩,?_,?_,?_,?_⟩
  · simpa only [normSq,map_pow,map_add,RingHom.comp_apply] using congrArg i p.first
  · simpa only [normSq,map_pow,map_add,RingHom.comp_apply] using congrArg i p.second
  · simpa only [normSq,map_pow,map_add,RingHom.comp_apply] using congrArg i p.third
  simp only [t,p.force,term,map_div₀,map_pow,map_add,map_mul,RingHom.comp_apply]

lemma Forces.closed [IsAlgClosed E]
    (p : Forces k D s r x y z a b c d e f g h l n u v)
    (L : Law D) (t : D s=1) (a₀ : ∀ c,D (k c)=0) :
    ∃ W, Law W ∧ (∀ q,D q=0 → W q=0) ∧ W s=0 ∧ W z=1 := by
  let K:=LineFlex.constants L
  have : IsAlgClosed K := LineGaps.closed L
  let j : ℝ →+* K:=k.codRestrict K a₀
  obtain ⟨i,m⟩:=LinePlaces.variable_map (i:=K.subtype) L t (fun a=>a.property)
  have h₀ : ¬AlgebraicOver i.fieldRange.subtype z:=by
    intro q
    have w:=algebraic (g:=j g) (h:=j h) (α:=j l) (β:=j n) (γ:=j u) (δ:=j v)
      m L t (fun a=>a.property) (ExitFlip.separate j p.positive p.left) (ExitFlip.separate j p.positive p.right)
      p.first p.second p.third p.lengths.1 p.lengths.2.1 p.lengths.2.2 p.force q
    exact p.parallel ((map_eq_zero_iff _ j.injective).mp w)
  obtain ⟨W,d,y,e,g⟩:=show ∃ W, Law W ∧ (∀ (x:K), W (K.subtype x)=0) ∧ W s=0 ∧ W z=1 from by
    obtain ⟨W,d,l,g⟩:=LineKinetic.vary h₀
    exact ⟨W,d,fun x=>l ⟨_,⟨_,m.base x⟩⟩,l ⟨_,⟨_,m.var⟩⟩,g⟩
  exact ⟨W,d,fun x b=>y ⟨x,b⟩,e,g⟩

end
end Three.ExitForce
