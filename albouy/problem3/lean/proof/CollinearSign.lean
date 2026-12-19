import CollinearCount

/-! Every directed edge has one fixed sign relative to the first edge at the generic point. -/
namespace Three.Collinear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {E : Type} [Field E] {φ : Phase →+* E} {Z D F : E → E}


lemma normalized (φ : Phase →+* E) (j) : Place.unit φ j ⋆₃ Place.unit φ j=1 := by
  have n := Place.radius φ j
  rw [Place.unit,normed,mul_dot,dot_mul,←base2,inv_mul_cancel_left₀ n,inv_mul_cancel₀ n]

lemma bySign {U W : V E} (a : U ⋆₃ U=1) (b : W ⋆₃ W=1) (z : U ×₃ W=0)
    (c : ℝ →+* E) : ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧ W=c σ • U := by
  obtain ⟨d,rfl⟩ := Symmetry.Gram.Coordinates.proportional z (a.trans_ne one_ne_zero)
  rw [mul_dot,dot_mul,a,mul_one] at b
  have e : (d-1)*(d+1)=0 := by linear_combination b
  rcases mul_eq_zero.mp e with u|u
  · exact ⟨1,Or.inl rfl,by rw [map_one,sub_eq_zero.mp u]⟩
  exact ⟨-1,Or.inr rfl,by rw [map_neg,map_one,eq_neg_of_add_eq_zero_left u]⟩

def Signed (σ : Edge → ℝ) := σ .x=1 ∧ ∀ j, σ j=1 ∨ σ j= -1
def Same (φ : Phase →+* E) (σ : Edge → ℝ) :=
  ∀ j, Place.unit φ j=φ (sc (σ j)) • Place.unit φ .x

theorem signs (w : Ruler.At m h ℓ S φ) (s : Ruler.Straight S) :
    ∃ σ, Signed σ ∧ Same φ σ := by
  have a : B .x (φ ∘ position) ×₃ B .y (φ ∘ position)=0 := w.straight s
  have z (j : Edge) : Place.unit φ .x ×₃ Place.unit φ j=0 := by
    rw [Place.unit,Place.unit,normed,normed,scaled_cross,cross_scaled]
    have f : B .x (φ ∘ position) ×₃ B j (φ ∘ position)=0 := by
      cases j
      · exact cross_self _
      · exact a
      change B .x (φ ∘ position) ×₃ (B .x (φ ∘ position)+B .y (φ ∘ position))=0
      rw [cross_sum,cross_self,a,zero_add]
    rw [f,smul_zero,smul_zero]
  obtain ⟨u,i,k⟩ := bySign (normalized φ .x) (normalized φ .y) (z .y) (φ.comp sc)
  obtain ⟨v,l,b⟩ := bySign (normalized φ .x) (normalized φ .z) (z .z) (φ.comp sc)
  let σ : Edge → ℝ := fun j => match j with | .x => 1 | .y => u | .z => v
  refine ⟨σ,⟨rfl,?_⟩,?_⟩
  · intro j
    cases j
    · exact Or.inl rfl
    · exact i
    exact l
  intro j
  cases j
  · change Place.unit φ .x=φ (sc 1) • _
    rw [map_one,map_one,one_smul]
  · exact k
  exact b

end
end Three.Collinear
