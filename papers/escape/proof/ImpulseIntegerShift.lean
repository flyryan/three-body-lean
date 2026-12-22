import ImpulseIntegerHeight

/-! The three real centers have different signs, with the first exactly zero. -/
namespace Three.ImpulseInteger
noncomputable section
open RealPhase hiding State
open Filter Topology ImpulseGeometry ImpulseBridge
variable (m : Data)

lemma middle : shift (PathForce.A m) .x seed = 0 := by
  norm_num [shift,Bx,Dx,dot3]

lemma negative : shift (PathForce.A m) .y seed < 0 := by
  apply div_neg_of_neg_of_pos _ (transverse_pos m .y)
  rw [By,Dy]
  norm_num [dot3]
  linarith [m.h₁]

lemma positive : 0 < shift (PathForce.A m) .z seed := by
  apply div_pos _ (transverse_pos m .z)
  rw [Bz,Dz]
  norm_num [dot3]
  linarith [m.h₂]

lemma shifted : Function.Injective (fun e => shift (PathForce.A m) e seed) := by
  have a : shift (PathForce.A m) .y seed ≠ shift (PathForce.A m) .x seed :=
    ((negative m).trans_eq (middle m).symm).ne
  have b : shift (PathForce.A m) .x seed ≠ shift (PathForce.A m) .z seed :=
    (lt_of_eq_of_lt (middle m) (positive m)).ne
  have c := ((negative m).trans (positive m)).ne
  intro e f h
  cases e <;> cases f
  · rfl
  · exact (a.symm h).elim
  · exact (b h).elim
  · exact (a h).elim
  · rfl
  · exact (c h).elim
  · exact (b.symm h).elim
  · exact (c.symm h).elim
  · rfl

/-- No mass inequalities beyond positivity. -/
theorem meets : Eligible m seed :=
  ⟨independent,height_pos m,factors_pos m,
    fun _ _ h => Or.inl (fun e => h (shifted m e)),ImpulseBridge.force m (v:=speeds) independent⟩

end
end Three.ImpulseInteger
