module

public import Tide.Limit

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

variable {f g : ℝ → ℂ} {p q : ℤ} {A B : ℂ}
namespace Leading

lemma of_eq (h : Leading p f A) (e : f =ᶠ[𝓝[>] 0] g) : Leading p g A :=
  Tendsto.congr' (e.mono fun x i=>by rw [Ray,Ray,i]) h

lemma unique (h : Leading p f A) (e : Leading p f B) : A=B :=
  tendsto_nhds_unique h e

lemma sub (h : Leading p f A) (i : Leading p g B) : Leading p (fun x=>f x-g x) (A-B) := by
  unfold Leading at *
  exact (h.sub i).congr fun x=>by simp [Ray,mul_sub]

lemma add (h : Leading p f A) (i : Leading p g B) : Leading p (fun x=>f x+g x) (A+B) := by
  unfold Leading at *
  exact (h.add i).congr fun x=>by simp [Ray,mul_add]

lemma mul (h : Leading p f A) (i : Leading q g B) : Leading (p+q) (fun x=>f x*g x) (A*B) := by
  unfold Leading at *
  apply (h.mul i).congr'
  filter_upwards [self_mem_nhdsWithin] with x (k:0<x)
  rw [Ray,Ray,Ray,zpow_add₀ (Complex.ofReal_ne_zero.mpr k.ne')]
  ring

lemma lower (h : Leading p f A) (e : A≠0) (i : Leading (p+q) (fun x=>f x*g x) (A*B)) :
    Leading q g B := by
  unfold Leading at *
  have k := i.div h e
  rw [mul_div_cancel_left₀ _ e] at k
  apply k.congr'
  filter_upwards [self_mem_nhdsWithin,h.eventually_ne e] with x (j : 0<x) r
  rw [Pi.div_apply,div_eq_iff r,Ray,Ray,Ray,zpow_add₀ (Complex.ofReal_ne_zero.mpr j.ne')]
  ring

lemma bump (h : Leading p f A) (k : p<q) : Leading q f 0 := by
  have v : Leading (q-p) (fun _=>1) 0 := by
    unfold Leading
    simpa [show Ray (q-p) (fun _=>1)=(fun x:ℝ=>(↑(x^(q-p)):ℂ)) by
      ext x; simp [Ray]] using (vanishing _ (sub_pos.mpr k)).ofReal
  simpa only [sub_add_cancel,zero_mul,one_mul] using v.mul h

end Leading

end Tide
