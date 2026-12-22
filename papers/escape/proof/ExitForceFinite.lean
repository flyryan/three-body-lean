import ExitForceTriple

/-! The other two branches need not be distinct from one another. -/
namespace Three.ExitForce
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitFlip
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x y z r u v w : E} {D H : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b c d e f g h : K} {R : Type} [Field R] [Algebra R E]


variable [FiniteDimensional R E] [IsGalois R E]

theorem finite [IsAlgClosed K] {α β γ δ : K} (base : Base R j) (m : Param i s j)
    (l : Law D) (d₀ : D s=1) (f₀ : ∀ k,D (i k)=0)
    (k₁ : SplitPair a b c d) (k₂ : SplitPair a b e f)
    (q : r^2=normSq s (i a) (i b)) (g₁ : x^2=normSq s (i c) (i d))
    (g₂ : y^2=normSq s (i e) (i f)) (n₀ : r≠0) (n₁ : x≠0) (n₂ : y≠0)
    (p : D (D z)=term s r (i g) (i h) + term s x (i α) (i β) + term s y (i γ) (i δ)) :
    g=0 := by
  have y₀:=isolate base m l d₀ f₀ k₁ k₂ q g₁ g₂ n₁ n₂
    (axis_mem m α β) (axis_mem m γ δ) (connect l d₀ n₀ _ _ _ _ _ _ p)
  have y₁ : admits D r (s*(i (4*g)*s+i (4*h))) := by
    rw [map_mul,map_mul,map_ofNat]
    unfold axis at y₀
    convert y₀ using 1
    ring
  have e₁:=obstruction (LinePlaces.charts m base.finite l d₀ f₀) q y₁
  exact (mul_eq_zero.mp e₁).resolve_left (by norm_num)

end
end Three.ExitForce
