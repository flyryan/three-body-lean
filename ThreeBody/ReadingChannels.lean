module

public import ThreeBody.ReadingSums

/-! # Combining the linear and quadratic terms with the inverse weights -/
@[expose] public section
noncomputable section
namespace ThreeBody.Recovery.Stored

variable {b : Row} {d : Data}

/-- A row of the proposed inverse, before division by 2^128. -/
def applyRow (b : Row) (y : Report) : ℝ := ∑ j : Slot, val b j * y j

def action {n : ℕ} (s : Rows) (v : Fin n → ℝ) : Report :=
  fun j => ∑ k : Fin n, col s k j * v k

lemma commute {n : ℕ} (b : Row) (s : Rows) (v : Fin n → ℝ) :
    applyRow b (action s v) = ∑ k : Fin n, applyRow b (col s k) * v k := by
  simp only [applyRow,action,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

lemma linear_sum (hb : b.length=14) (hs : d.linear.length=12) (i : Fin 12) :
    (residual d i b : ℝ) = ∑ k : Fin 12,
      |(if i=k then (divisor:ℝ)*scale else 0) - applyRow b (col d.linear k)| := by
  rw [residual,total_eq hs,Int.cast_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [Nat.zero_add,Int.cast_abs,Int.cast_sub,Int.cast_ite,Int.cast_mul,Int.cast_zero,
    dot_real hb,applyRow,col,Fin.val_inj]

lemma quadratic_sum (hb : b.length=14) (hs : d.quad.length=78) :
    (quadratic d b : ℝ) = ∑ k : Fin 78, |applyRow b (col d.quad k)| := by
  rw [quadratic,total_eq hs,Int.cast_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [Int.cast_abs,dot_real hb,applyRow,col]

lemma linear_bound (hb : b.length=14) (hs : d.linear.length=12) (i : Fin 12) (v : State) :
    |(divisor:ℝ)*scale*v i - applyRow b (action d.linear v)| ≤ (residual d i b:ℝ)*‖v‖ := by
  have hx (k : Fin 12) : |v k| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm v k
  have h := Seven.Cube.sum_bound v _ (norm_nonneg _) hx (linear_sum hb hs i).ge
  rw [commute]
  simpa only [sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true] using h

lemma quadratic_bound (hb : b.length=14) (hs : d.quad.length=78)
    {w : Fin 78 → ℝ} {ρ : ℝ} (hr : 0≤ρ) (hw : ∀ k, |w k| ≤ ρ) :
    |applyRow b (action d.quad w)| ≤ (quadratic d b:ℝ)*ρ := by
  rw [commute]
  exact Seven.Cube.sum_bound w _ hr hw (quadratic_sum hb hs).ge

end ThreeBody.Recovery.Stored
