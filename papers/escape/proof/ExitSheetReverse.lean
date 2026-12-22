import ExitSheetChange

/-! Opposite signs at infinity give one automorphism reversing all three roots. -/
namespace Three.ExitSheet
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates LineValue ExitTrace ExitGauge ExitLift ExitFour ExitAlphabet ExitPulse
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b : Edge→ℝ} {l e f : Edge} {r : Edge → E} {k : ℝ →+* K}
  [Algebra R E] [FiniteDimensional R E] [IsGalois R E] [IsAlgClosed K]


theorem reverse (p : ExitGauge.Frame R i D s) (q : Roots (i.comp k) s r a b)
    (o : isolated l a) (h : same a b r) :
    ∃ σ : E ≃ₐ[R] E, σ ∘ r= -r := by
  obtain ⟨j,m,g⟩:=p.base
  have ch:=LinePlaces.charts m g.finite p.law p.step p.fix
  obtain ⟨P,rfl,z⟩:=ch.back
  obtain ⟨σ,u⟩:=ExitFour.choose g m ch.nonzero z.full z.vanish q o h
    (show (1:ℝ)^2=1 by norm_num) (show (1:ℝ)^2=1 by norm_num)
  obtain ⟨τ,v⟩:=ExitFour.choose g m ch.nonzero z.full z.vanish q o h
    (show (-1:ℝ)^2=1 by norm_num) (show (-1:ℝ)^2=1 by norm_num)
  refine ⟨σ.trans τ.symm,?_⟩
  funext e
  have t : r e^2∈j.fieldRange := by
    rw [q.square]
    exact ExitFlip.basic m _ _
  have eq : σ (r e)^2=τ (r e)^2 := by rw [←map_pow,←map_pow,g.fixed _ t,g.fixed _ t]
  have n : σ (r e)≠τ (r e) := by
    intro a
    have y:=u e
    rw [a] at y
    have d:=k.injective (y.unique (v e))
    simp only [masks,ite_self] at d
    norm_num at d
  have w := (eq_or_eq_neg_of_sq_eq_sq _ _ eq).resolve_left n
  rw [Pi.neg_apply,Function.comp_apply,AlgEquiv.trans_apply,w,map_neg,AlgEquiv.symm_apply_apply]

end
end Three.ExitSheet
