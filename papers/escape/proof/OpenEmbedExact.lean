import OpenEmbedPair

/-! The first evaluation is injective over the rational function field of the clock. -/
namespace Three.OpenEmbed
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitSeries ExitLift ExitAlphabet ExitFour
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E} {k : ℝ →+* K}
  {a b : Edge → ℝ} {r : Edge → E} {p : Expr}


omit [CharZero K] [CharZero E] in
lemma parameter (m : Param i s j) (k : ℝ →+* K) :
    (polyMap j).comp (mapRingHom k) = eval₂RingHom (i.comp k) s := by
  ext a
  · change polyMap j ((C a).map k) = (C a).eval₂ (i.comp k) s
    rw [map_C,m.const,eval₂_C]; rfl
  · change polyMap j (X.map k) = X.eval₂ (i.comp k) s
    rw [map_X,m.X,eval₂_X]

omit [CharZero K] [CharZero E] in
theorem algebraic (m : Param i s j) (h : Rel (i.comp k) s x) :
    IsAlgebraic j.fieldRange x := by
  obtain ⟨f,n,r⟩ := h
  let φ : Polynomial ℝ →+* E := (polyMap j).comp (mapRingHom k)
  have u : Function.Injective φ :=
    j.injective.comp ((IsFractionRing.injective (Polynomial K) (FieldOf K)).comp
      (Polynomial.map_injective k k.injective))
  let ψ := φ.codRestrict j.fieldRange fun p=>⟨LineChart.put K (p.map k),rfl⟩
  have v : Function.Injective ψ := fun _ _ e=>u (congrArg Subtype.val e)
  refine ⟨f.map ψ,(Polynomial.map_ne_zero_iff v).mpr n,?_⟩
  rw [aeval_def,eval₂_map]
  change f.eval₂ φ x = 0
  rw [show φ = eval₂RingHom (i.comp k) s from parameter m k]
  exact r

end
end Three.OpenEmbed
