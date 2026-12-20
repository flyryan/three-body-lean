module

public import Brine.Root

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
lemma quick_add (x : Quick k f) (y : Quick k g) : Quick k (fun t=>f t+g t) := x.add y

lemma Track.cube (w : Track n (fun t=>f t^3)) (l : Tendsto f atTop (𝓝 a)) (h : 0<a) :
    Track n f := by
  cases n with
  | zero => exact track_zero l
  | succ n =>
    have m:=w.ready.rate (l.pow 3)
    have d:=((l.const_mul a).const_add (a^2)).add (l.pow 2)
    have k : Quick 1 (fun t=>a-f t) := by
      refine (m.mul (d.inv₀ (by positivity)).neg).congr ?_
      filter_upwards [l.eventually (lt_mem_nhds h)] with t ht
      change 0<f t at ht
      field_simp
      ring
    refine tune l k ?_
    intro g r u
    have y:= r.ready.rate u
    have e := quick_add (y.mul ((u.const_add a).add l).neg) (k.mul (l.const_add (2*a)))
    refine ⟨_,_,r.add ((w.sub (r.pow 3)).mul (track_const _ (3*a^2)⁻¹)),
      e.mul (tendsto_const_nhds (x:=(3*a^2)⁻¹)),?_⟩
    exact Eventually.of_forall fun t=>by
      field_simp
      ring

lemma Bound.slide (l : Bound p n) : Bound (shiftOp p) (n+1) := by
  intro i h
  cases i with
  | zero=>simp [shiftOp]
  | succ i=>exact (l i (by omega)).trans (by omega)

lemma Track.shift (x : Track n f) : Track (n+1) (fun t=>f t/t) := by
  obtain ⟨p,k,l⟩:=x
  exact ⟨_,k.shift,l.slide⟩

lemma inv_clock (n : ℕ) : Track n (fun t=>t⁻¹) := by
  simpa only [one_div] using ((track_const n 1).shift.down (Nat.le_succ n))

lemma Track.div (x : Track n f) (y : Track n g) (l : Tendsto g atTop (𝓝 a)) (z : a≠0) :
    Track n (fun t=>f t/g t) := by simpa only [div_eq_mul_inv] using x.mul (y.inverse l z)

end Brine
