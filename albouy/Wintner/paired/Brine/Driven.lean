module

public import Brine.Cycle

@[expose] public section
noncomputable section
namespace Brine
open Set Filter Topology Polynomial Horizon Finset
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {n k l m : ℕ} {a b c : ℝ} {f g h : ℝ → ℝ} {p q : Deck}
variable {A B C₀ : ps}
lemma Track.reduced (r : Track n f) (y : Track n g) :
    Track n (fun t=> f t + (g t)/t^3) :=
  r.add (y.delay.down (by omega))

lemma All.damped (r : All h) (d : ∀ᶠ t in atTop, HasDerivAt g (h t/t^k/t) t)
    (l : Tendsto g atTop (𝓝 a)) (e : 0<k) : Read g (pc a) := by
  have w (j : ℕ) : All (fun t=>t^k*(g t-a)/t^j) := by
    induction j with
    | zero=>simpa using (show All (fun t=>t^k*(g t-a)) from fun n=>(r n).gain e d l)
    | succ j ih=>
      intro n
      refine ((ih n).shift.down (Nat.le_succ n)).congr (Eventually.of_forall fun t=>?_)
      simp only [pow_succ,div_eq_mul_inv,mul_inv]
      ring
  rw [←zero_add (pc a)]
  refine ((Read.shift (w (k-1))).add (fixed a)).congr ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t v
  have l : t^(k-1)=t^k/t := by rw [eq_div_iff v.ne',←pow_succ,Nat.sub_add_cancel e]
  rw [l]
  field_simp
  ring

lemma Track.val (r : Track n h) (d : ∀ᶠ t in atTop, HasDerivAt g (h t/t^k/t) t)
    (l : Tendsto g atTop (𝓝 a)) (e : 0<k) (b₀ : Tendsto h atTop (𝓝 b)) :
    Tendsto (fun t=>t^k*(g t-a)) atTop (𝓝 (-b/k)) := by
  obtain ⟨p,y,_⟩:=r
  have z:=y.raise e d l
  have j := primitive_eq _ (show 0<0+k by omega) (p 0)
  have t:=primitive_degree (0+k) (p 0)
  have w:=eq_C_of_natDegree_le_zero (t.trans (y.degree 0 (by omega)))
  have u : derivative (primitive (0+k) (p 0))=0 := by rw [w,derivative_C]
  rw [u] at j
  have v:=congrArg (fun p:ℝ[X]=>p.coeff 0) j
  rw [zero_sub,coeff_neg,coeff_C_mul] at v
  refine (show (liftOp k p 0).coeff 0 = -b/k from ?_) ▸ z.value
  rw [eq_div_iff (by exact_mod_cast e.ne' : (k:ℝ)≠0),←tendsto_nhds_unique y.value b₀]
  unfold liftOp
  rw [←v,neg_neg,mul_comm,zero_add]

end Brine
