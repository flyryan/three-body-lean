import ShearMotion

/-! A single ordinary noncollinear state keeps the Gram determinant nonzero in the generic field. -/
namespace Three.Shear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SquareClasses
variable {E : Type} [Field E] {D F : E → E} {x y : V E} {d : Law D}
  {B : Subring E} {i j k : E}
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot} {φ : Phase →+* E}


lemma regular (a : x ⋆₃ x≠0) (b : y ⋆₃ y≠0) (c : (x+y) ⋆₃ (x+y)≠0)
    (n : (x ×₃ y) ⋆₃ (x ×₃ y)≠0) : Good x y ∧ Good y x ∧ Good (x+y) y := by
  rw [cross_sq] at n
  have i : (x ⋆₃ y)^2-(y ⋆₃ y)*(x ⋆₃ x)≠0 := by
    intro e
    apply n
    linear_combination -e
  refine ⟨⟨a,b,i⟩,⟨b,a,?_⟩,⟨c,b,?_⟩⟩
  · rw [dot_comm y x,mul_comm (x ⋆₃ x)]
    exact i
  rw [add_dot,add_dot,dot_add,dot_add,dot_comm y x]
  intro e
  apply i
  linear_combination e

lemma sides (φ : Phase →+* E) :
    φ (rootVar .x)*φ (rootVar .x)=(φ ∘ Xcol) ⋆₃ (φ ∘ Xcol) ∧
    φ (rootVar .y)*φ (rootVar .y)=(φ ∘ Ycol) ⋆₃ (φ ∘ Ycol) ∧
    φ (rootVar .z)*φ (rootVar .z)=((φ ∘ Xcol)+(φ ∘ Ycol)) ⋆₃ ((φ ∘ Xcol)+(φ ∘ Ycol)) :=
  ⟨Place.base2 φ .x,Place.base2 φ .y,Place.base2 φ .z⟩

lemma valid (w : Ruler.At m h ℓ S φ) (a : ∃ r∈S, area r≠0) :
    Good (φ ∘ Xcol) (φ ∘ Ycol) ∧ Good (φ ∘ Ycol) (φ ∘ Xcol) ∧
      Good ((φ ∘ Xcol)+(φ ∘ Ycol)) (φ ∘ Ycol) := by
  have v (t) := mul_ne_zero (Place.radius φ t) (Place.radius φ t)
  obtain ⟨i,j,k⟩ := sides φ
  apply regular (by rw [←i];exact v _) (by rw [←j];exact v _) (by rw [←k];exact v _)
  rw [←map_cross,←map_dot]
  rintro e
  obtain ⟨r,l,b⟩ := a
  have h := (w.vanishes (normalXY ⋆₃ normalXY)).mp e _ (Set.mem_image_of_mem relative l)
  rw [map_dot,read_area (w.valid _ l)] at h
  exact (norm_positive b).ne' h

end
end Three.Shear
