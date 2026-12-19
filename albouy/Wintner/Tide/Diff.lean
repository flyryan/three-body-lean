module

public import Tide.Multiply

@[expose] public section
noncomputable section
namespace Tide
open Set Filter Topology Polynomial
open Foam Horizon Reef
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "bk" => PowerSeries (PowerSeries ℝ)
local notation "bc" => (PowerSeries.C (R:=ps))
local notation "bx" => (PowerSeries.X (R:=ps))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
local notation "atₑ" => (PowerSeries.coeff (R:=ps))

variable {f g : ℝ → ℝ} {A B : bk}
namespace Read
lemma shift (h : Read f A) : Read (fun t => f t/t) (bx*A) := by
  intro n
  obtain ⟨p,k,v⟩ := h n
  refine ⟨_,k.shift.down (by omega),fun j i h => ?_⟩
  cases j with
  | zero =>
    simp only [zero_add,PowerSeries.coeff_zero_eq_constantCoeff,map_mul,
      PowerSeries.constantCoeff_X,zero_mul,map_zero]
    cases i with
    | zero => simp [shiftOp]
    | succ i => exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (k.degree i (by omega)) (by omega))
  | succ j =>
    rw [Nat.succ_add,PowerSeries.coeff_succ_X_mul]
    exact v j i (by omega)

lemma eps : Read (fun t => 1/t) bx := by simpa only [mul_one] using one.shift

/-- The derivative recurrence at every depth comes from integrating an actual
asymptotic expansion, never from differentiating an error term. -/
theorem derive (h : Read f A) (v : Read g B)
    (d : ∀ᶠ x in atTop, HasDerivAt f (g x/x) x) (l : Tendsto g atTop (𝓝 0))
    (n : ℕ) : atₑ (n+1) B = δ (atₑ n A) - pc ((n:ℝ)+1) * atₑ (n+1) A -
      tick (atₑ (n+1) A) := by
  ext k
  obtain ⟨q,w,e⟩ := v (n+1+k)
  have key : 0=0 → q 0=0 := fun _ => (w.origin l).trans (map_zero _)
  obtain ⟨c,a⟩ := w.lift (r:=0) (g:=f) key (by omega)
    (by simpa only [pow_zero,div_one] using d)
  simp only [pow_zero,one_mul] at a
  obtain ⟨p,hp,r⟩ := (h.sub (fixed c)) (n+1+k)
  have eq : derivative (p (n+1+k)) - C ((n+1+k:ℕ):ℝ) * p (n+1+k)=q (n+1+k) := by
    rw [hp.unique a (n+1+k) le_rfl]
    simpa only [liftOp,Nat.add_zero] using primitive_eq (n+1+k) (by omega) (q (n+1+k))
  have j := congrArg (fun y : ℝ[X] => y.coeff k) eq
  have y := r n (k+1) (by omega)
  rw [show n+(k+1)=n+1+k by omega] at y
  simp only [map_sub,PowerSeries.coeff_C] at y
  have vz : atₚ (k+1) (if n=0 then pc c else 0)=0 := by split <;> simp
  rw [vz,sub_zero] at y
  rw [coeff_sub,coeff_derivative,coeff_C_mul,r _ _ le_rfl,e _ _ le_rfl,y] at j
  simp only [map_sub,PowerSeries.coeff_C,Nat.succ_ne_zero,ite_false,sub_zero,
    Nat.cast_add,Nat.cast_one] at j
  rw [map_sub,map_sub,tick_coeff,PowerSeries.coeff_derivative,PowerSeries.coeff_C_mul]
  linear_combination -j
end Read

end Tide
