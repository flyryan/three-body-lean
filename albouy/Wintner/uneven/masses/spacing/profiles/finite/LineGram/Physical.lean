module

public import LineGram.Products

@[expose] public section
namespace LineGram
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial LinePorts Finset
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


variable {F : Frame} {m : Col}
local notation "u" => share F m
local notation "Y" => left F m
local notation "Z" => right F m
local notation "A" => F.params m
local notation "P" => spread F m
local notation "T" => tension F m
local notation "R" => inertia F m


lemma constraint (h : Chart F m) (a : (A).a=0) (d : (A).d=0) :
    (A).l*P=((A).e-(A).p-(A).b)*T-((A).k-1)*(A).p*P := by
  rw [drift_parameter h]
  linear_combination second_moment h d + ((A).k-1)*first_moment h a d

lemma balanced (h : Chart F m) (a : (A).a=0) (d : (A).d=0) :
    LinePairs.balance A=0 := by
  refine LinePairs.eliminate (spread_pos h).ne' (drift_parameter h) ?_ (constraint h a d)
  rw [first_moment h a d,stiffness h]
  ring1

lemma admissible (h : Chart F m) (s : StrictMono F.X) (w : LineVary.Live A) :
    LinePairs.Admissible A := by
  refine ⟨nonsingular h s,w,allowed h s,fun a d=>⟨?_,balanced h a d⟩⟩
  rintro ⟨b,p,e⟩
  have t:=constraint h a d
  rw [b,p,e,sub_zero,sub_zero,zero_mul,mul_zero,zero_mul,sub_zero] at t
  exact w ⟨b,a,d,p,(mul_eq_zero.mp t).resolve_right (spread_pos h).ne',e⟩

end

end LineGram
