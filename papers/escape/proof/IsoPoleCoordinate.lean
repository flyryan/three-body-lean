import IsoPoleSubring

/-! Polynomials in a moving coordinate over the whole differential constant field. -/
namespace Three.IsoPole
noncomputable section
open ZPlane Polynomial
variable {E : Type*} [Field E] {D : E → E} {x y z w v c : E} {A : Subring E}


def coeff (d : Law D) (w : E) : Subring E :=
  (eval₂RingHom (LineFlex.constants d).subtype w).range

lemma here (d : Law D) (w : E) : w∈coeff d w :=
  ⟨X,eval₂_X _ _⟩

lemma fixed (d : Law D) (w : E) (k : D x=0) : x∈coeff d w :=
  ⟨C (⟨x,k⟩ : LineFlex.constants d),eval₂_C _ _⟩

lemma noetherian (d : Law D) (w : E) : IsNoetherianRing (coeff d w) := by
  unfold coeff
  infer_instance

lemma regular_coeff (d : Law D) (k : D w∈coeff d w) : regular (coeff d w) D := by
  rintro _ ⟨p,rfl⟩
  let K:=LineFlex.constants d
  change D (eval₂ K.subtype w p)∈_
  rw [ZPlane.derivative_eval (j:=K.subtype) d (fun a : K=>a.property)]
  exact (coeff d w).mul_mem (show eval₂ K.subtype w (derivative p) ∈ coeff d w from
    ⟨derivative p,rfl⟩) k

theorem no_inverse [CharZero E] (d : Law D) (j : D w≠0) (q : w*v=1) :
    v∉coeff d w := by
  rintro ⟨p,rfl⟩
  let K:=LineFlex.constants d
  have y : AlgebraicOver K.subtype w := by
    refine ⟨X*p-1,?_,?_⟩
    · intro e
      have g:=congrArg (Polynomial.eval 0) e
      simp at g
    rw [eval₂_sub,eval₂_mul,eval₂_X,eval₂_one]
    exact sub_eq_zero.mpr q
  exact j (y.fixed d fun a : K=>a.property)

end
end Three.IsoPole
