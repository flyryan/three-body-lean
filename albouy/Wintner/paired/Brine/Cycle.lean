module

public import Brine.Delay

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
lemma Track.limit (r : Track n f) : ∃ a,Tendsto f atTop (𝓝 a) := by
  obtain ⟨_,k,_⟩:=r
  exact ⟨_,k.value⟩

lemma Track.damped (r : Track n f) (d : ∀ᶠ t in atTop, HasDerivAt g (f t/t^k/t) t)
    (l : Tendsto g atTop (𝓝 a)) (e : 0<k) :
    Track (n+k) g := by
  have w := r.gain e d l
  have c (j : ℕ) : Track (n+j) (fun t=>t^k*(g t-a)/t^j) := by
    induction j with
    | zero=>simpa using w
    | succ j ih=>
      refine ih.shift.congr (Eventually.of_forall fun t=>?_)
      simp only [pow_succ,div_eq_mul_inv,mul_inv]
      ring
  refine ((c k).add (track_const _ a)).congr ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t v
  rw [mul_div_cancel_left₀ _ (by positivity),sub_add_cancel]

lemma All.delay (r : All f) : Read (fun t=>f t/t^3) 0 := by
  refine (Read.shift (f:=fun t=>f t/t/t) (fun n=>((r n).shift.shift).down (by omega))).congr ?_
  exact Eventually.of_forall fun t=>by simp only [div_eq_mul_inv,←inv_pow];ring

lemma Track.resonant (r : Track n f) (e : 0<n)
    (d : ∀ᶠ t in atTop,HasDerivAt (fun s=>s^3*(g s-a)) (f t/t) t) :
    Track (n+3) g := by
  obtain ⟨_,k⟩:=r.limit
  refine ((r.slow e k d).add (track_const _ a)).congr ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t v
  rw [mul_div_cancel_left₀ _ (by positivity),sub_add_cancel]

lemma All.resonant (r : All f) (k : Tendsto f atTop (𝓝 b))
    (d : ∀ᶠ t in atTop,HasDerivAt (fun s=>s^3*(g s-a)) (f t/t) t) :
    Read g (pc a+pc b*px) := by
  refine ((fixed a).add (r.slow k d)).congr ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t v
  rw [mul_div_cancel_left₀ _ (by positivity),add_sub_cancel]

lemma Track.advance (r : Track n f)
    (d : ∀ᶠ t in atTop,HasDerivAt (fun s=>s^3*(g s-a)) (f t/t) t) :
    Track (n+1) g := by
  rcases Nat.eq_zero_or_pos n with e|e
  · subst n
    obtain ⟨u,h⟩:=r.limit
    have l : Tendsto (fun t=>t*(f t/t-0)) atTop (𝓝 u) := by
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t v
      rw [sub_zero,mul_div_cancel₀ _ v.ne']
    refine (track_const 1 a).change ?_
    refine ((slope d l).lim.div_atTop tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t v
    simp only [id_eq,sub_zero,pow_one]
    field_simp
  exact (r.resonant e d).down (by omega)

end Brine
