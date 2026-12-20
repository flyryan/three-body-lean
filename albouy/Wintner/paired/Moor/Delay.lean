module

public import Moor.Quiet

@[expose] public section
noncomputable section
namespace Moor
open Set Filter Topology Brine Horizon Jetty
open scoped Classical Matrix ContDiff
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cc" => (PowerSeries.constantCoeff (R:=ℝ))
local notation "dc" => (PowerSeries.coeff (R:=ℝ) 1)
local notation "coef" => (PowerSeries.coeff (R:=ℝ))
variable {A B C₀ E F P Q T H : ps} {a b j c h t : ℝ}
variable {f g l z : ℝ→ℝ} {p q : Deck} {i n k m : ℕ}
namespace Bare
lemma damped (a:Read f A) (r:All g)
    (d:∀ᶠ s in atTop,HasDerivAt f (g s/s^3/s) s):Bare f A:=by
  apply driven a ((far r).scale (1/3))
  filter_upwards [d] with s l
  convert l using 1
  ring
lemma resonant (a:Read f A) (r:All g)
    (d:∀ᶠ s in atTop,HasDerivAt (fun t=>t^3*(f t-b)) (g s/s) s):Bare f A:=by
  apply home a ((Triple.const b).plus ((far r).scale (1/3)))
  filter_upwards [d,eventually_gt_atTop 0] with s l u
  have z:= (l.div ((hasDerivAt_id' s).fun_pow 3) (pow_ne_zero 3 u.ne')).add_const b
  refine HasDerivAt.congr_of_eventuallyEq (f:=fun t=>t^3*(f t-b)/t^3+b) ?_ ?_
  · convert z using 1
    norm_num
    field_simp
    ring
  filter_upwards [lt_mem_nhds u] with t v
  change 0<t at v
  rw [mul_div_cancel_left₀ _ (by positivity),sub_add_cancel]
lemma cube (a:Read f A) (z:cc A≠0) (b:Bare (fun s=>f s^3) B):Bare f A:=by
  have w:A≠0:=fun h=>z (by rw [h,map_zero])
  have g:=Triple.mk a (rfl:row f 1=row f 1) (rfl:row f 2=row f 2)
  have k:=(g.mul g).mul g
  simp only [←pow_two,show ∀x:ℝ,x^2*x=x^3 by intros;ring] at k
  have r:row f 1=0:=by
    have l:=k.next.symm.trans b.next
    apply (mul_eq_zero.mp (show 3*A^2*row f 1=0 by rw [←l];ring)).resolve_left
    exact mul_ne_zero (by intro h; have := congrArg cc h; norm_num [map_ofNat] at this) (pow_ne_zero 2 w)
  refine ⟨a,r,?_⟩
  have l:=k.last.symm.trans b.last
  rw [r] at l
  apply (mul_eq_zero.mp (show 3*A^2*row f 2=0 by rw [←l];ring)).resolve_left
  exact mul_ne_zero (by intro h; have := congrArg cc h; norm_num [map_ofNat] at this) (pow_ne_zero 2 w)
end Bare

end Moor
