import TurnGaloisMap

/-! Rationality of a sum over the distinct conjugates. -/
namespace Three.TurnGalois
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnSum LineConjugates
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {k : ℝ →+* K} {α : ℝ} {β : E}
open scoped Classical
variable {J : Type*} [Field J] [Algebra J E] [FiniteDimensional J E]


def Complete (J : Type*) [Field J] [Algebra J E] (w : E) (F : Finset E) : Prop :=
  ∀ x : E, x∈F ↔ ∃ σ : E ≃ₐ[J] E, σ w=x

omit [CharZero E] in
theorem orbit (J : Type*) [Field J] [Algebra J E] [FiniteDimensional J E] (w : E) :
    ∃ F : Finset E, F.Nonempty ∧ Complete J w F := by
  let _:=Fintype.ofFinite (E ≃ₐ[J] E)
  refine ⟨Finset.univ.image (fun σ : E ≃ₐ[J] E => σ w),?_,?_⟩
  · exact Finset.univ_nonempty.image _
  · intro x
    simp only [Finset.mem_image,Finset.mem_univ,true_and]

omit [CharZero E] [FiniteDimensional J E] in
theorem permute (c : Complete J w F) (σ : E ≃ₐ[J] E) : F.image σ=F := by
  ext x
  rw [Finset.mem_image,c x]
  constructor
  · rintro ⟨y,h,rfl⟩
    obtain ⟨τ,rfl⟩:=(c y).mp h
    exact ⟨τ.trans σ,rfl⟩
  · rintro ⟨τ,rfl⟩
    exact ⟨_,(c _).mpr ⟨τ.trans σ.symm,rfl⟩,σ.apply_symm_apply (τ w)⟩

omit [CharZero K] [CharZero E] in
theorem rational [IsGalois J E] (b : Base J j) (c : Complete J w F)
    (f : E → E) (g : ∀ (σ : E ≃ₐ[J] E) (x : E), σ (f x)=f (σ x)) :
    ∑ x ∈ F, f x ∈ j.fieldRange := by
  apply (b _).mpr
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  simp only [map_sum,g]
  rw [←Finset.sum_image σ.injective.injOn,permute c σ]

end
end Three.TurnGalois
