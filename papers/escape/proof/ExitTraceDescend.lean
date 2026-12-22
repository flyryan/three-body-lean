import ExitTraceMove

/-! Averaging the inhomogeneous first-order equation in a finite Galois extension. -/
namespace Three.ExitTrace
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates ExitHermite
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z r u v w : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h c q m t : K}


open LineAverage

variable [Algebra R E] [FiniteDimensional R E] [IsGalois R E]

omit [CharZero K] in
theorem descend (g : Base R j) (p : Param i s j) (l : Law D) (d : D s=1)
    (f : ∀ a,D (i a)=0) (u : x ∈ j.fieldRange) (v : y∈j.fieldRange) (w : z∈j.fieldRange)
    (e : x*D r-y*r=z) :
    ∃ B ∈ j.fieldRange,x*D B-y*B=z := by
  let _ := Fintype.ofFinite (E ≃ₐ[R] E)
  obtain ⟨n,h⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α:=E ≃ₐ[R] E)).ne'
  let a : Fin (n+1) ≃ (E ≃ₐ[R] E) := (Fintype.equivFinOfCardEq h).symm
  have step (k : Fin (n+1)) : x*D (a k r)-y*a k r=z := by
    have y₀ := congrArg (a k) e
    rw [map_sub,map_mul,map_mul,g.fixed _ u,g.fixed _ v,g.fixed _ w,
      LineConjugates.commute g p l d f] at y₀
    exact y₀
  refine ⟨_,(moments g a r).1,?_⟩
  rw [derive l,←avg_mul,←avg_mul,←avg_sub]
  simp_rw [step]
  exact avg_const _

end
end Three.ExitTrace
