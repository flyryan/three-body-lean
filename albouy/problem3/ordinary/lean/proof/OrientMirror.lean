import SpinRangeFinal

/-! A plane reflection is its own inverse. Angular momentum transforms as an axial vector. -/
namespace Three.Orient
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace SpinEnergy Filter Topology
variable {m : Data} {r z : Snapshot} {n x y : V ℝ} {I : Set ℝ} {Q W : ℝ → Triple} {s t : ℝ} {k : ℕ} {c : Fin k → ℝ} {D : Set ℝ}


theorem mirror_self (n : V ℝ) : mirror n n = -n := by
  by_cases h : n=0
  · rw [h,SpanSpace.normal_zero,neg_zero]
  rw [mirror,mul_div_cancel_right₀ _ (norm_positive h).ne',two_smul]
  abel

theorem undo (n x : V ℝ) : mirror n (mirror n x) = x := by
  rw [show mirror n x = x-(2*(n ⋆₃ x)/(n ⋆₃ n)) • n from rfl,
    mirror_sub,mirror_smul,mirror_self,smul_neg,mirror]
  abel

theorem undo_state (n : V ℝ) (r : Snapshot) : flip n (flip n r) = r := by
  simp [SpanSpace.flip,SpanSpace.swap,undo]

theorem exterior (h : n ≠ 0) (x y : V ℝ) :
    mirror n x ×₃ mirror n y = -(mirror n (x ×₃ y)) := by
  have a := spatial_basis x y n n
  rw [dot_comm _ n,dot_comm x n,dot_comm y n,cross_flip y n,cross_flip n x] at a
  rw [mirror,mirror,Axial.sub_cross,cross_diff,cross_scaled,scaled_cross,
    cross_diff,cross_scaled,cross_self,smul_zero,sub_zero,mirror]
  have v := (norm_positive h).ne'
  funext i
  have w := congrFun a i
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul] at w ⊢
  field_simp
  linarith only [w]

end
end Three.Orient
