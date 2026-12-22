import IsoAlgebraTranscendental

/-! Transcendence over the full field of constants for an arbitrary scalar solution. -/
namespace Three.IsoAlgebra
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineBranch LineAverage LinePolynomial LineChart LineConjugates IsoEquation
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {D : E → E} {R b : E} {e : K}
  {i : K →+* E} {j : FieldOf K →+* E} {a : ℝ} {k : ℝ →+* K}


theorem closed_field [IsAlgClosed E] {c : ℝ →+* E}
    (p : 0<a) (l : Law D) (d : D R=1) (f : ∀ t, D (c t)=0)
    (s : Sol D R b (c a)) :
    ∃ W, Law W ∧ (∀ t, D t=0 → W t=0) ∧ W R=0 ∧ W b=1 := by
  let U := LineFlex.constants l
  have : IsAlgClosed U := LineGaps.closed l
  let k : ℝ →+* U := c.codRestrict U f
  obtain ⟨W,u,w,t,y⟩ := vary (i:=U.subtype) (k:=k) (b:=b) p l d
    (fun a => a.property) s
  exact ⟨W,u,fun x h => w ⟨x,h⟩,t,y⟩

theorem free {c : ℝ →+* E} (p : 0<a) (l : Law D) (d : D R=1)
    (f : ∀ t, D (c t)=0) (s : Sol D R b (c a)) :
    ∃ W, Law W ∧ (∀ t, D t=0 → W t=0) ∧ W R=0 ∧ W b=1 := by
  let g := algebraMap E (AlgebraicClosure E)
  obtain ⟨T,r,y⟩ := extend_rule g.injective (l.post g)
  have t (x : E) : g (D x) = T (g x) := (y x).symm
  have h : T (g R) = 1 := by rw [←t,d,map_one]
  have k : ∀ x, T ((g.comp c) x)=0 := by
    intro x
    rw [RingHom.comp_apply,←t,f,map_zero]
  obtain ⟨W,u,w,x,v⟩ := closed_field p r h k ((mapped g t _).mpr s)
  obtain ⟨V,j,a₁,q⟩ := LineZero.restrict g u (v.symm ▸ one_ne_zero : W (g b)≠0)
  refine ⟨V,j,fun x h => a₁ _ (w _ ?_),a₁ _ x,q⟩
  rw [←t,h,map_zero]

omit [CharZero K] in
theorem rational_field {c : ℝ →+* E} (p : 0<a) (l : Law D) (d : D R=1)
    (f : ∀ t, D (c t)=0) (s : Sol D R b (c a))
    (m : Param i R j) (g : ∀ t, D (i t)=0) :
    ¬AlgebraicOver j.fieldRange.subtype b := by
  obtain ⟨W,u,w,r,v⟩ := free p l d f s
  have x := LineConjugates.vanishes m u r (fun t => w _ (g t))
  intro a
  exact one_ne_zero (v.symm.trans (a.fixed u (fun t => x _ t.property)))

end
end Three.IsoAlgebra
