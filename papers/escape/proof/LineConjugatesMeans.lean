import LineConjugatesCommute

/-! The two moments descend under a complete list of symmetries of the extension. -/
namespace Three.LineConjugates
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineBalance LineAverage
variable {K R E : Type*} [Field K] [Field R] [Field E] [CharZero K] [CharZero E]
  {s x A B : E} {D T : E → E} {i : K →+* E} {j : FieldOf K →+* E}


variable [Algebra R E] {n : ℕ}

omit [CharZero E] in
theorem invariant (r : Fin (n+1) ≃ (E ≃ₐ[R] E)) (σ : E ≃ₐ[R] E) (x : E) :
    σ (avg fun j => r j x) = avg (fun j => r j x) := by
  let e := (r.trans (Equiv.mulLeft σ)).trans r.symm
  have h (y : Fin (n+1)) : r (e y) x=σ (r y x) := by
    simp only [e,Equiv.trans_apply,Equiv.apply_symm_apply]
    exact AlgEquiv.mul_apply σ (r y) x
  simp only [avg,map_div₀,map_sum,map_add,map_one,map_natCast]
  simpa only [h] using congrArg (fun z : E => z/((n:E)+1)) (e.sum_comp (fun j => r j x))

omit [CharZero K] [CharZero E] in
theorem moments [FiniteDimensional R E] [IsGalois R E] (b : Base R j)
    (r : Fin (n+1) ≃ (E ≃ₐ[R] E)) (x : E) :
    avg (fun j => r j x) ∈ j.fieldRange ∧
    LineSpread.spread (fun j => r j x) ∈ j.fieldRange := by
  have descent (u : E) : avg (fun j => r j u)∈j.fieldRange :=
    (b _).mpr ((IsGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => invariant r σ u)
  refine ⟨descent x,?_⟩
  let y := avg (fun j => r j x)
  have h (u : Fin (n+1)) : r u ((x-y)^2)=(r u x-y)^2 := by
    rw [map_pow,map_sub,show r u y=y from invariant r _ x]
  have v := descent ((x-y)^2)
  simp_rw [h] at v
  exact v

end
end Three.LineConjugates
