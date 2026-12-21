module

public import LineMirror.Class

@[expose] public section
namespace LineMirror
noncomputable section
open scoped Matrix Classical
open Four Horizon Beam LineGuard LineCurve Set Filter Topology


open MvPolynomial
def sitesIn (d n : ℕ) : Set ℝ := {x : ℝ | Lift d x n}

theorem dense (n : ℕ) {d : ℕ} (h : 0<d) : Dense (sitesIn d n) := by
  rw [Metric.dense_iff]
  intro x ε w
  obtain ⟨r,a⟩:=exists_nat_gt (1/ε)
  let b := 1+(d:ℤ)*r
  have bd : 0<(d:ℝ):=by positivity
  have bp : 0<(b:ℝ):=by unfold b;push_cast;positivity
  let z := (x*(b:ℝ)-n)/d
  let k := (n:ℤ)+(d:ℤ)*⌊z⌋
  refine ⟨(k:ℝ)/b,?_,⟨k,b,bp.ne',div_mul_cancel₀ _ bp.ne',by simp [k],by simp [b]⟩⟩
  have e : (k:ℝ)≤x*b:=by
    have y:=(le_div_iff₀ bd).mp (show (⌊z⌋:ℝ)≤(x*(b:ℝ)-n)/d from Int.floor_le z)
    unfold k
    push_cast
    linarith
  have f : x*b-(k:ℝ)<d := by
    have y:=(div_lt_iff₀ bd).mp (show (x*(b:ℝ)-n)/d<(⌊z⌋:ℝ)+1 from Int.lt_floor_add_one z)
    unfold k
    push_cast
    linarith
  have g : (d:ℝ)<ε*b := by
    have l:=mul_lt_mul_of_pos_left ((div_lt_iff₀ w).mp a) bd
    unfold b
    push_cast
    linarith
  rw [Metric.mem_ball,dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ bp).mpr e))]
  have k' : x-ε < (k:ℝ)/b := (lt_div_iff₀ bp).mpr (by linarith)
  linarith

/-- Pick a single dense subset of the rationals before choosing either
remaining site or any masses. Actual motions occur exactly on the diagonal. -/
theorem rational_set :
    ∃ D : Set ℝ, Dense D ∧ (∀ x∈D,∃ t : ℚ, (t:ℝ)=x) ∧
    ∀ x∈D,∀ y∈D,2<x → (Possible x (y+2) ↔ x=y) := by
  obtain ⟨q,r⟩:=residual
  obtain ⟨n,u⟩:=(eventual r).exists
  obtain ⟨d,k,h⟩:=(u.and (eventually_gt_atTop 0)).exists
  exact ⟨sitesIn d n,dense n h,fun _ p=>Lift.rational p,fun _ p _ s=>class_test r k p s⟩

end

end LineMirror
