import IncidenceField

/-! A rational parametrization of arbitrary nonzero area vectors. The first edge is A cross N and the second is a rescaling of B cross N. -/
namespace Three.Incidence
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {K : Ideal Normals} {E : Type} [Field E] {c : ℝ →+* E} {N A B : V E}


open Place

def factor (N A B : V E) := -((A ×₃ N) ⋆₃ B)

def pair (N A B : V E) := pack (A ×₃ N) ((factor N A B)⁻¹ • (B ×₃ N))

def project (c : ℝ →+* E) (N A B : V E) : R →+* E := eval₂Hom c (pair N A B)

lemma product (N A B : V E) :
    (A ×₃ N) ×₃ (B ×₃ N)=factor N A B • N := by
  rw [double_cross,cross_dot_r,zero_smul,zero_sub,factor,neg_smul]

lemma exact_area (d : factor N A B≠0) :
    (A ×₃ N) ×₃ ((factor N A B)⁻¹ • (B ×₃ N))=N := by
  rw [cross_scaled,product,inv_smul_smul₀ d]

lemma projected (c : ℝ →+* E) (d : factor N A B≠0) :
    (project c N A B).comp atArea=eval₂Hom c N := by
  apply MvPolynomial.ringHom_ext
  · intro t
    rw [RingHom.comp_apply,atArea,eval₂Hom_C,project,eval₂Hom_C,eval₂Hom_C]
  intro i
  rw [RingHom.comp_apply,atArea,eval₂Hom_X',eval₂Hom_X']
  let φ := project c N A B
  have x : φ ∘ Xd=A ×₃ N := funext fun j => eval₂Hom_X' c (pair N A B) (.inl j)
  have y : φ ∘ Yd=(factor N A B)⁻¹ • (B ×₃ N) :=
    funext fun j => eval₂Hom_X' c (pair N A B) (.inr j)
  have v : φ ∘ (Xd ×₃ Yd)=N := by rw [map_cross,x,y,exact_area d]
  exact congrFun v i

lemma section_at (k : x₀ ×₃ y₀≠0) :
    ∃ a b : V ℝ, factor (x₀ ×₃ y₀) a b=1 ∧ pair (x₀ ×₃ y₀) a b=pack x₀ y₀ := by
  obtain ⟨a,l⟩ := recover k (cross_dot_l x₀ y₀)
  obtain ⟨b,j⟩ := recover k (cross_dot_r x₀ y₀)
  have g : factor (x₀ ×₃ y₀) a b=1 := by
    apply smul_left_injective ℝ k
    dsimp only
    rw [←product,l,j,one_smul]
  exact ⟨a,b,g,by rw [pair,l,j,g,inv_one,one_smul]⟩

end
end Three.Incidence
