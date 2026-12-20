module

public import Jetty.Euler

@[expose] public section
noncomputable section
namespace Jetty
open Set Filter Topology Horizon Brine
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "coef" => (PowerSeries.coeff (R:=ℝ))
variable {f g h k : ℝ→ℝ} {A B C E F K H : ps} {x a b c : ℝ}
/-- The Euler equation in the cube-root parameter. -/
def Flow (f g : ℝ→ℝ) : Prop := ∀ᶠ t in atTop, HasDerivAt f (3*g t/t) t

lemma transform (d : Flow f g) :
    ∀ᶠ t in atTop,HasDerivAt (fun s=>f s/s) ((3*g t-f t)/t^1/t) t := by
  filter_upwards [d,eventually_gt_atTop (0:ℝ)] with t h r
  convert h.fun_div (hasDerivAt_id' t) r.ne' using 1
  field_simp

lemma top_coefficient {p : Deck} {n:ℕ} (b : Bound p (3*n)) :
    (p (3*n)).coeff n= -((3*n+1 : ℕ):ℝ)*(liftOp 1 p (3*n)).coeff n := by
  have j:=primitive_eq (3*n+1) (Nat.succ_pos _) (p (3*n))
  have w:=congrArg (fun t:Polynomial ℝ=>t.coeff n) j
  have h:=b (3*n) le_rfl
  have r:=(primitive_degree (3*n+1) (p (3*n)))
  have y:=Polynomial.coeff_eq_zero_of_natDegree_lt (show
      (primitive (3*n+1) (p (3*n))).natDegree<n+1 by omega)
  simp only [Polynomial.coeff_sub,Polynomial.coeff_derivative,y,zero_mul,
    zero_sub,Polynomial.coeff_C_mul] at w
  rw [liftOp,neg_mul]
  exact w.symm

theorem commute (w : Read f A) (r : Read g B) (d : Flow f g) : δ A=B := by
  ext n
  obtain ⟨p,h,o,v⟩:=(((Brine.fixed 3).mul r).sub w) (3*n)
  obtain ⟨q,m,_,l⟩:=w (3*n)
  have j:=h.raise (r:=1) (by decide) (transform d) (w.lim.div_atTop tendsto_id)
  have e : Fits f (liftOp 1 p) (3*n) := by
    apply j.change
    refine (show Tiny (3*n) (fun _=>0) by simp [Tiny]).congr ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t a
    field_simp
    ring
  have t:=top_coefficient o
  rw [v _ le_rfl,map_sub,PowerSeries.coeff_C_mul, e.unique m _ le_rfl,l _ le_rfl] at t
  rw [δ_coeff]
  push_cast at t
  linarith

end Jetty
