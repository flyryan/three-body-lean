import ShapeRankLaw

/-! A vanishing three-term law has a unique coefficient of the minority sign. -/
namespace Three.ShapeRank
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RealPhase.Data.Trace RatioVertex RatioTrace Ruler Symmetry ShapeTime ShapeChoice
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ} {a : ℝ} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {n : V ℝ} {k : ℝ} {z : Snapshot} {b f : ℝ} {w : Edge → ℝ}


def minority (w : Edge → ℝ) (t : Edge) :=
  0 < w (Axial.right t) / w (Axial.left t) ∧ 0 < -w t / w (Axial.left t)

lemma choose (z : m.Valid r) (g : law w r) (d : ∀ i, w i ≠ 0) :
    ∃ t,minority w t := by
  have i:=length_pos z .x
  have j:=length_pos z .y
  have k:=length_pos z .z
  unfold law at g
  rcases lt_or_gt_of_ne (d .x) with x|x <;>
    rcases lt_or_gt_of_ne (d .y) with y|y <;>
    rcases lt_or_gt_of_ne (d .z) with t|t
  · exact False.elim ((add_neg (add_neg (mul_neg_of_neg_of_pos x (pow_pos i 2))
      (mul_neg_of_neg_of_pos y (pow_pos j 2))) (mul_neg_of_neg_of_pos t (pow_pos k 2))).ne g)
  · exact ⟨.z,div_pos_of_neg_of_neg y x,div_pos_of_neg_of_neg (neg_lt_zero.mpr t) x⟩
  · exact ⟨.y,div_pos_of_neg_of_neg t x,div_pos_of_neg_of_neg (neg_lt_zero.mpr y) x⟩
  · exact ⟨.x,div_pos t y,div_pos (neg_pos.mpr x) y⟩
  · exact ⟨.x,div_pos_of_neg_of_neg t y,div_pos_of_neg_of_neg (neg_lt_zero.mpr x) y⟩
  · exact ⟨.y,div_pos t x,div_pos (neg_pos.mpr y) x⟩
  · exact ⟨.z,div_pos y x,div_pos (neg_pos.mpr t) x⟩
  exact False.elim ((add_pos (add_pos (mul_pos x (pow_pos i 2))
    (mul_pos y (pow_pos j 2))) (mul_pos t (pow_pos k 2))).ne' g)

lemma triple (c : m.CartesianMotion I p v) (u : s∈I) (d : ∀ i,w i ≠ 0)
    (g : ∀ x∈I,law w (p x,v x)) : fixed m (p s,v s) := by
  obtain ⟨t,h₁,h₂⟩:=choose (Trace.valid c _ (holds u)) (g s u) d
  refine ((ShapeSingle.ordinary (t:=t) c u h₁ h₂).mp ?_).2
  intro x j
  unfold ShapeSingle.relation
  have f:=d (Axial.left t)
  field_simp
  linear_combination read t (g x j)

end
end Three.ShapeRank
