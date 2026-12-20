module

public import Jetty.Mark

@[expose] public section
noncomputable section
namespace Jetty
open Set Filter Topology Horizon Brine
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "coef" => (PowerSeries.coeff (R:=ℝ))
variable {f g h k : ℝ→ℝ} {A B C E F K H : ps} {x a b c : ℝ}
variable {Ω:Type} [Field Ω] {w v:Profile}
variable {P:Spot Ω w} {u y z d e r:Ω}
namespace Clear

/-- The weighted Euler derivative stays regular and specializes to zero.
The only radical allowed to vanish is the one defining the weight. -/
lemma derivative (a:Clear P A y) : Clear P (poly w * δ A) 0 := by
  induction a with
  | fixed a=>rw [δ_fixed,mul_zero];exact zero P
  | variableX=>
    rw [δ_X]
    simpa only [zero_mul] using (factor P).mul ((variableX (P:=P)).neg)
  | radical v b=>exact weighted P b
  | add h g l r=>
    rw [δ_add,mul_add]
    simpa only [zero_add] using l.add r
  | mul h g l r=>
    rw [δ_mul,mul_add,←mul_assoc,mul_left_comm (poly w) _ (δ _)]
    simpa only [zero_mul,mul_zero,zero_add] using (l.mul g).add (h.mul r)
  | @over A B C y z h g u eq l r=>
    have k := ((l.sub (r.mul (h.over g u eq))).over g u
      (C:=poly w * δ C) (by rw [eq,δ_mul]; ring))
    simpa only [zero_mul,sub_zero,zero_div] using k

lemma rad_derivative (P:Spot Ω w) :
    Clear P (denom w * δ (denom w)) P.mark := by
  have j:=congrArg δ P.branch.square
  rw [δ_square,dpoly,mul_assoc] at j
  have k : (2:ps)≠0 := by
    intro h
    rw [←one_add_one_eq_two] at h
    have e:=congrArg PowerSeries.constantCoeff h
    rw [map_add,map_one,map_zero] at e
    norm_num at e
  rw [mul_left_cancel₀ k j]
  simpa only [sub_zero,Spot.mark] using (tag P w).sub (factor P)

end Clear

end Jetty
