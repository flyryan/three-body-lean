import IncidenceParameters

/-! Construct the parameter field over the quotient by a prime normal ideal. -/
namespace Three.Incidence
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {K : Ideal Normals} {E : Type} [Field E] {c : ℝ →+* E} {N A B : V E}


lemma normalMap (φ : Normals →+* E) : eval₂Hom (φ.comp C) (φ ∘ X)=φ := by
  apply MvPolynomial.ringHom_ext
  · intro t
    rw [eval₂Hom_C]
    rfl
  intro i
  rw [eval₂Hom_X']
  rfl

set_option maxHeartbeats 600000 in
lemma free (z : K.IsPrime) {D : Prop}
    (g : ∀ {E : Type} [Field E] {c : ℝ →+* E} {N A B : V E}, Free K c N A B → D) : D := by
  let _ := z
  let U := Normals ⧸ K
  let T := MvPolynomial Idx U
  let L := FractionRing T
  let ι := algebraMap T L
  have i : Function.Injective ι := IsFractionRing.injective T L
  let j : Normals →+* T := C.comp (Ideal.Quotient.mk K)
  let φ := ι.comp j
  let a : V T := fun l => X (.inl l)
  let b : V T := fun l => X (.inr l)
  refine g (c:=φ.comp C) (N:=φ ∘ X) (A:=ι ∘ a) (B:=ι ∘ b) ⟨?_,?_⟩
  · rw [normalMap]
    ext f
    rw [RingHom.mem_ker]
    change ι (C (Ideal.Quotient.mk K f))=0 ↔ _
    rw [map_eq_zero_iff ι i,map_eq_zero_iff _ (MvPolynomial.C_injective _ _)]
    exact Ideal.Quotient.eq_zero_iff_mem
  intro n k x y
  let u : U →+* ℝ := Ideal.Quotient.lift K (eval n) (fun _ t => k t)
  let ψ : T →+* ℝ := eval₂Hom u (pack x y)
  refine specialize j a b ι i ψ n x y ?_ ?_ ?_
  · apply RingHom.ext
    intro f
    change ψ (C (Ideal.Quotient.mk K f))=eval n f
    rw [show ψ (C (Ideal.Quotient.mk K f))=u (Ideal.Quotient.mk K f) from eval₂Hom_C _ _ _]
    rfl
  · exact funext fun l => MvPolynomial.eval₂Hom_X' u (pack x y) (.inl l)
  exact funext fun l => MvPolynomial.eval₂Hom_X' u (pack x y) (.inr l)

end
end Three.Incidence
