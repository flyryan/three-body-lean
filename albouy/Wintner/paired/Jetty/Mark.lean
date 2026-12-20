module

public import Jetty.Clear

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
namespace Spot

def tag (P:Spot Ω w) (v:Profile) := 1+P.ext v.1*P.pt
def mark (P:Spot Ω w) := P.tag w

lemma mark_ne (P:Spot Ω w) : P.mark≠0 := by
  intro h
  have a:=P.linear 1 w.1 (by rw [map_one];exact h)
  exact one_ne_zero a.1

end Spot

namespace Clear
lemma tag (P:Spot Ω w) (v:Profile) : Clear P (Horizon.first v) (P.tag v) :=
  (one P).add ((fixed v.1).mul variableX)

lemma dpoly (v:Profile) : δ (poly v) = 2*(Horizon.first v-poly v) := by
  have h : δ 2=0 := by simpa using δ_const 2
  simp only [poly,Horizon.first,δ_add,δ_one,δ_mul,δ_square,δ_fixed,h,δ_X]
  ring

lemma weighted (P:Spot Ω w) (b : Branch v (denom v) (invr v)) :
    Clear P (poly w * δ (denom v)) 0 := by
  have r:denom v*δ (denom v)=Horizon.first v-poly v := by
    have l:=congrArg δ b.square
    rw [δ_square,dpoly] at l
    exact mul_left_cancel₀ (by intro h;rw [←one_add_one_eq_two] at h;have v:=congrArg PowerSeries.constantCoeff h;rw [map_add,map_one,map_zero] at v;norm_num at v : (2:ps)≠0) (by linear_combination l)
  by_cases k:P.read (lifted v)=0
  · have c:=P.sole b k
    subst v
    have z:=(at_root P).mul ((tag P w).sub (factor P))
    rw [←P.branch.square,sq,mul_assoc,r]
    simpa only [zero_mul] using z
  · have y:=radical (P:=P) v b
    have t:=((tag P v).sub ((y.pow 2).congr b.square rfl)).over y k r.symm
    simpa only [zero_mul] using (factor P).mul t

end Clear

end Jetty
