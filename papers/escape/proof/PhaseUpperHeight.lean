import PhaseUpperPlane

/-! Two further strict prime inclusions from the static plane to a point. -/
namespace Three.PhaseUpper
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch MvPolynomial SpinAxis AxisRoom 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r : Snapshot} {S : Set Snapshot} {t : Edge}
  {j : Bool} {P : Ideal R} {q : Point} {w : Bool → V ℝ}

theorem plane_height (t : Edge) (n : ∀ j, w j≠0) : (RingHom.ker (spanMap t w)).height≤4 := by
  have p : (RingHom.ker (spanMap t w)).IsPrime := RingHom.ker_isPrime _
  let P := RingHom.ker (sliceMap t w)
  let Q := RingHom.ker (eval (spanOf t w 1 1))
  have h : P.IsPrime := RingHom.ker_isPrime _
  have v : Q.IsPrime := RingHom.ker_isPrime _
  have x : RingHom.ker (spanMap t w)<P := by
    refine lt_of_le_not_ge (fun f i => slice_iff.mpr (span_iff.mp i 1)) ?_
    intro e
    obtain ⟨i,k⟩ := Function.ne_iff.mp (n false)
    have l : Axial.axis t false X i-C (w false i)∈P :=
      slice_iff.mpr fun a => by rw [test_axis];simp
    have r := span_iff.mp (e l) 0 0
    rw [test_axis] at r
    exact k (by simpa using r)
  have y : P<Q := by
    refine lt_of_le_not_ge (fun _ i => slice_iff.mp i 1) ?_
    intro e
    obtain ⟨i,k⟩ := Function.ne_iff.mp (n true)
    have l : Axial.axis t true X i-C (w true i)∈Q := by
      rw [RingHom.mem_ker,test_axis];simp
    have r := slice_iff.mp (e l) 0
    rw [test_axis] at r
    exact k (by simpa using r)
  have q := Ideal.height_add_one_le_of_lt_of_isPrime x
  have u := (Ideal.height_add_one_le_of_lt_of_isPrime y).trans (Freedom.position_bound v)
  have l : P.height≤5 := (ENat.add_le_add_iff_right (show (1:ℕ∞)≠⊤ by simp)).mp (by
    rw [show (5:ℕ∞)+1=6 by norm_num];exact u)
  exact (ENat.add_le_add_iff_right (show (1:ℕ∞)≠⊤ by simp)).mp (by
    rw [show (4:ℕ∞)+1=5 by norm_num];exact q.trans l)

end
end Three.PhaseUpper
