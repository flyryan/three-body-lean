import ExitPoleChart

/-! A rational primitive after extracting its chosen square-root character. -/
namespace Three.ExitPole
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial 
variable {K : Type} [Field K] [CharZero K] {p q N P B : K[X]} {a : K} {j : ℕ}
  {E : Type} [Field E] {D : E → E} {x : E} {φ : K[X] →+* E} {ι : FieldOf K →+* E}


theorem polynomial [IsAlgClosed K] (l : Law D)
    (d : D (polyMap ι X)=1) (c : ∀ a,D (polyMap ι (C a))=0)
    (s : simple N) (r : x ∈ ι.fieldRange) (e : law (polyMap ι) D j N P x) :
    ∃ B : K[X], x=polyMap ι B ∧ 2*N*derivative B-(j:K[X])*derivative N*B=2*P := by
  have inj : Function.Injective (polyMap ι) :=
    ι.injective.comp (LineChart.parameter K).inj
  obtain ⟨p,q,n,a,u⟩:=LinePolynomial.cover ι r
  have h:=eq_C_of_degree_eq_zero (constant s a n (clear l d c inj e u))
  let b:=q.coeff 0
  have bn : b≠0 := fun z=>n (h.trans (by rw [show q.coeff 0=0 from z,map_zero]))
  let B:=C b⁻¹*p
  have hb : x=polyMap ι B := by
    rw [show B=C b⁻¹*p from rfl,map_mul,←u,←mul_assoc,←map_mul,
      show q=C b from h,←map_mul,inv_mul_cancel₀ bn,map_one,map_one,one_mul]
  refine ⟨B,hb,?_⟩
  apply inj
  rw [hb] at e
  unfold law at e
  rw [step l d c] at e
  simp only [map_sub,map_mul,map_natCast,map_ofNat]
  exact e

end
end Three.ExitPole
