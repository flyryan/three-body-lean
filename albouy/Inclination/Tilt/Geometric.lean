module

public import Tilt.Answer

/-! The geometric converse. Either symmetry forces a right angle.
Being in the plane perpendicular to L forces angle zero. -/
@[expose] public section
noncomputable section
namespace Tilt
open Set
open scoped Matrix Real

variable {L : V ℝ} {x : Q ℝ} {i j : Idx} {b : Bool} {M : System}

theorem zero_tilt (hl : L ≠ 0) (hn : plane x ≠ 0) (h : comp (M.centered x) L = 0) :
    tilt L (plane x) = 0 := by
  have d (i) : (x i-x 2) ⬝ᵥ L = 0 := by
    rw [← M.difference x,sub_dotProduct]
    exact sub_eq_zero.mpr ((congrFun h i).trans (congrFun h 2).symm)
  have z : (plane x) ⨯₃ L = 0 := by
    rw [plane,cross_cross_eq_smul_sub_smul,d,d,zero_smul,zero_smul,sub_zero]
  have t := cross_dot_cross (plane x) L (plane x) L
  rw [z,zero_dotProduct,dotProduct_comm (plane x) L] at t
  obtain ⟨p,_,e⟩ := cosine_spec hl hn
  have c : cosine L (plane x) = 1 := by
    apply (sq_eq_sq₀ p zero_le_one).mp
    rw [one_pow]
    apply mul_right_cancel₀ (dot_pos hl).ne'
    apply mul_right_cancel₀ (dot_pos hn).ne'
    rw [e,one_mul,sq,mul_comm (L ⬝ᵥ L)]
    exact (sub_eq_zero.mp t.symm).symm
  rw [tilt,c,Real.arccos_one]

theorem normal_move (L p : V ℝ) (b : Bool) : L ⬝ᵥ (p ⨯₃ move L b p) = 0 := by
  cases b <;>
    simp only [move,Bool.false_eq_true,ite_false,ite_true,mirror,map_neg,map_sub,
      map_smul,cross_self,dotProduct_neg,dotProduct_sub,dotProduct_smul,
      dotProduct_zero,dot_cross_self,smul_zero,sub_zero,neg_zero]

theorem Sym.normal (s : Sym L b i j x) (ij : i ≠ j) : L ⬝ᵥ plane x = 0 := by
  have h (k) (ki : k ≠ i) (kj : k ≠ j) :
      L ⬝ᵥ ((x i-x k) ⨯₃ (x j-x k)) = 0 := by
    have a := normal_move L (x i-x k) b
    rw [move_sub,s,s,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne ki kj] at a
    exact a
  have cyc (a b c : V ℝ) : (a-c) ⨯₃ (b-c) = (b-a) ⨯₃ (c-a) := by
    rw [show c-a = -(a-c) by abel,show b-a=b-c-(a-c) by abel]
    rw [map_neg,cross_anticomm,map_sub _ (b-c) (a-c),cross_self,sub_zero]
  have flip (a b c : V ℝ) (e : L ⬝ᵥ ((a-c) ⨯₃ (b-c)) = 0) :
      L ⬝ᵥ ((b-c) ⨯₃ (a-c)) = 0 := by
    rw [← cross_anticomm (a-c) (b-c),dotProduct_neg,e,neg_zero]
  have t : (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨ (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) ∨
      (i=2 ∧ j=0) ∨ (i=0 ∧ j=2) := by unfold Idx at *; omega
  unfold plane
  rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h 2 (by decide) (by decide)
  · exact flip _ _ _ (h 2 (by decide) (by decide))
  · rw [cyc]
    exact h 0 (by decide) (by decide)
  · rw [cyc]
    exact flip _ _ _ (h 0 (by decide) (by decide))
  · rw [cyc,cyc]
    exact h 1 (by decide) (by decide)
  · rw [cyc,cyc]
    exact flip _ _ _ (h 1 (by decide) (by decide))

theorem Sym.right (s : Sym L b i j (M.centered x)) (ij : i ≠ j) :
    tilt L (plane x) = π/2 := by
  have h := s.normal ij
  rw [M.plane_centered] at h
  rw [tilt,cosine,h,abs_zero,zero_div,Real.arccos_zero]

end Tilt
