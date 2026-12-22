import IsoGlobalDegree

/-! Finite value at infinity despite the unbounded coefficient of the transported derivative. -/
namespace Three.IsoGlobal
noncomputable section
open IsoResidue LinePole LogPole LineField Locus Polynomial ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K}
  {p : K[X]} {x y A H L : E} {N : ℕ} {c : ℕ → E} {a b : K} {S : Subring E}


def bounded (φ : K[X] →+* E) (x : E) := ∃ a : K, LineField.limit φ x a

variable (t : LineField.Chart φ D Z δ)
include t
omit [CharZero K] [CharZero E] in
theorem infinity (v : x ≠ 0) (h : bounded φ H)
    (u : bounded φ (D A)) (q : bounded φ (A/φ X)) :
    bounded φ (H * ratio (IsoResidue.along D Z A) x) := by
  obtain ⟨b,l⟩:=h
  obtain ⟨j,m⟩:=u
  obtain ⟨k,s⟩:=q
  obtain ⟨r,_,g⟩:=LineField.limit.log_frac t v
  obtain ⟨a,p⟩:=log_frac t v
  have n:φ X≠0:=(map_ne_zero_iff _ t.inj).mpr X_ne_zero
  have w : ratio (IsoResidue.along D Z A) x = D A * ratio Z x - A/φ X * (φ X*ratio D x) := by
    unfold ratio IsoResidue.along
    rw [←mul_assoc (A/φ X),div_mul_cancel₀ _ n,sub_div,mul_div_assoc,mul_div_assoc]
  rw [w]
  exact ⟨_,l.mul ((m.mul g).sub (s.mul p))⟩

omit [CharZero K] [CharZero E] in
theorem laurent (v : φ X ^ 2 * x ∈ φ.range) (h : bounded φ x) :
    ∃ a b d : K, x = φ (C a) + φ (C b) / φ X + φ (C d) / (φ X)^2 := by
  obtain ⟨k,l⟩ := h
  obtain ⟨p,e⟩ := v
  let b:=p.divX.coeff 0
  let d:=p.coeff 0
  have n:φ X≠0:=(map_ne_zero_iff _ t.inj).mpr X_ne_zero
  have q (a : K) : LineField.limit φ (φ (C a)/φ X) 0 := by
    simpa using LineField.limit.fraction t.inj a 0
  have f := (q d).mul (q 1)
  rw [map_one,map_one,div_mul_div_comm,mul_one,←pow_two,zero_mul] at f
  have w : x - φ (C d)/φ X^2 - φ (C b)/φ X = φ p.divX.divX := by
    have j : (p.divX.divX * X + C b)*X+C d=p := by
      rw [show b=p.divX.coeff 0 by rfl,divX_mul_X_add]
      exact divX_mul_X_add _
    apply_fun φ at j
    rw [map_add,map_mul,map_add,map_mul,e] at j
    field_simp
    linear_combination -j
  have r:= LineField.limit.unique t.inj ⟨_,w.symm⟩ ((l.sub f).sub (q b))
  refine ⟨k-0-0,b,d,?_⟩
  linear_combination r
end
end Three.IsoGlobal
