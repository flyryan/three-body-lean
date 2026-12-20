module

public import Brine.Product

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
lemma Bound.lift (b : Bound p n) (r : ℕ) : Bound (liftOp r p) n :=
  fun i l=>(Nat.mul_le_mul_left _ (primitive_degree _ _)).trans (b i l)

lemma Track.gain (x : Track n h) (e : 0<k)
    (d : ∀ᶠ t in atTop, HasDerivAt g (h t/t^k/t) t) (l : Tendsto g atTop (𝓝 a)) :
    Track n (fun t=>t^k*(g t-a)) := by
  obtain ⟨_,w,b⟩:=x
  exact ⟨_,w.raise e d l,b.lift k⟩

lemma Track.react (x : Track n h) (e : 0<k)
    (d : ∀ᶠ t in atTop,HasDerivAt g (((k:ℝ)*g t+h t)/t) t)
    (l : Tendsto g atTop (𝓝 a)) : Track n g := by
  have w : ∀ᶠ t in atTop,HasDerivAt (fun t=>g t/t^k) (h t/t^k/t) t := by
    filter_upwards [d,eventually_gt_atTop 0] with t b v
    convert b.fun_div ((hasDerivAt_id' t).pow k) (show t^k≠0 by positivity) using 1
    simp only [Pi.pow_apply,mul_one]
    have r : t^(k-1)=t^k/t := by
      rw [eq_div_iff v.ne',←pow_succ,Nat.sub_add_cancel e]
    rw [r]
    field_simp
    ring
  refine (x.gain e w (l.div_atTop (tendsto_pow_atTop (α:=ℝ) e.ne'))).congr ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [sub_zero,mul_div_cancel₀ _ (by positivity)]

lemma Track.keep (x : Track n h) (e : 0<n)
    (z : Tendsto h atTop (𝓝 0)) (d : ∀ᶠ t in atTop,HasDerivAt g (h t/t) t) :
    Track n g := by
  obtain ⟨p,a,b⟩:=x
  obtain ⟨c,y⟩:=a.lift (r:=0) (by simp [a.origin z]) (by omega) (by simpa using d)
  simp only [pow_zero,one_mul] at y
  have v : Track n (fun t=>g t-c) := ⟨_,y,b.lift 0⟩
  simpa only [sub_add_cancel] using v.add (track_const n c)

lemma Track.detrend (x : Track n h) (e : 0<n) (z : Tendsto h atTop (𝓝 a))
    (d : ∀ᶠ t in atTop,HasDerivAt g (h t/t) t) :
    Track n (fun t=>g t-a*Real.log t) := by
  apply (x.sub (track_const n a)).keep e (by simpa using z.sub_const a)
  filter_upwards [d,eventually_gt_atTop 0] with t y v
  rw [sub_div]
  simpa only [div_eq_mul_inv] using y.fun_sub ((Real.hasDerivAt_log v.ne').const_mul a)

end Brine
