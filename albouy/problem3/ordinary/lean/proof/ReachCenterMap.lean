import ReachPivot

/-! Specialize the kinetic center and the fixed plane to each represented position. -/
namespace Three.Reach
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {E : Type} [Field E] {φ : Phase →+* E} {Z D F : E → E}
  {g : ℝ →+* E} {Q U V₁ W A : Idx → E} {a b : E}
  {κ : Link (φ.comp sc) (RingHom.id ℝ)} {u : Triple} {e : V ℝ} {N : V E}
  {O T : Idx → E} {o w : Point} {z : ℝ}


lemma pivotMap (x : κ.vec (φ ∘ position) r.1.pair) (b : m.Valid r) :
    κ.vec (pivot m (φ.comp sc) (φ.comp sc ∘ ℓ) (φ ∘ position))
      (pivot m (RingHom.id ℝ) ℓ r.1.pair) := by
  have n : r.1.pair≠0 := fun h => Ruler.x_ne b (by rw [h];rfl)
  have d : κ.vec (φ.comp sc ∘ ℓ) ℓ := κ.refl ℓ
  apply κ.scale (κ.div (κ.const _) (κ.weightMap m x x) (Oval.positive m _ n).ne')
  rintro (i|i)
  · exact crossMap κ d (κ.axis x .x false) i
  exact crossMap κ d (κ.axis x .y false) i

lemma value (d : Ruler.At m h ℓ S φ) :
    spin m (φ.comp sc) (φ ∘ position) (φ ∘ velocity)=
      (φ.comp sc) m.mass • (φ.comp sc ∘ ℓ) := by
  refine d.value.trans ?_
  exact smap (φ.comp sc) m.mass ℓ

lemma represented (x : κ.vec (φ ∘ position) r.1.pair)
    (f : Flat (φ.comp sc ∘ ℓ) (φ ∘ position)) : Flat ℓ r.1.pair := by
  have d : κ.vec (φ.comp sc ∘ ℓ) ℓ := κ.refl ℓ
  exact ⟨κ.vanish (κ.dot d (κ.axis x .x false)) f.1,κ.vanish (κ.dot d (κ.axis x .y false)) f.2⟩

end
end Three.Reach
