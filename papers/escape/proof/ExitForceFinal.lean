import ExitForceData

/-! A first variation which cannot be algebraic over time. -/
namespace Three.ExitForce
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitFlip
variable {E : Type} [Field E] [CharZero E] {s x y z r : E} {D : E → E} {k : ℝ →+* E}
  {a b c d e f g h l n u v : ℝ}


theorem Forces.free (p : Forces k D s r x y z a b c d e f g h l n u v)
    (L : Law D) (t : D s=1) (a₀ : ∀ c,D (k c)=0) :
    ∃ W, Law W ∧ (∀ q,D q=0 → W q=0) ∧ W s=0 ∧ W z=1 := by
  let i:=algebraMap E (AlgebraicClosure E)
  obtain ⟨T,m,w⟩:=extend_rule i.injective (L.post i)
  have eq : ∀ z,T (i z)=i (D z):=w
  have f : ∀ c, T ((i.comp k) c)=0:=by intro c;rw [RingHom.comp_apply,eq,a₀,map_zero]
  have o : T (i s)=1:=by rw [eq,t,map_one]
  obtain ⟨W,q,c,d,e⟩:=(p.mapped i eq).closed m o f
  obtain ⟨V,g,b,w₀⟩:=LineZero.restrict i q (e.trans_ne one_ne_zero)
  refine ⟨V,g,fun x h => b _ (c _ ?_),b _ d,w₀⟩
  rw [eq,h,map_zero]

theorem Forces.transcendental (p : Forces k D s r x y z a b c d e f g h l n u v)
    (L : Law D) (t : D s=1) (a₀ : ∀ c,D (k c)=0)
    {K : Type} [Field K] {i : K →+* E} {j : FieldOf K →+* E}
    (m : Param i s j) (f₀ : ∀ c,D (i c)=0) : ¬AlgebraicOver j.fieldRange.subtype z := by
  obtain ⟨W,q,y,v,w⟩:=p.free L t a₀
  have a:=LineConjugates.vanishes m q v (fun c=>y _ (f₀ c))
  intro g₀
  exact one_ne_zero (w.symm.trans (g₀.fixed q (fun b=>a _ b.property)))

end
end Three.ExitForce
