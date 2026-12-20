module

public import Jetty.Place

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
/-- A witnessed quotient regular at a chosen place. -/
def Test (P:Spot Ω w) (A:ps) (y:Ω) : Prop :=
  ∃ a b : Hull, P.read b≠0 ∧ (a:ps)=A*b ∧ P.read a=y*P.read b

namespace Test

lemma given (P:Spot Ω w) (a : Hull) : Test P a (P.read a) :=
  ⟨a,1,by simp,by simp,by simp⟩

lemma unique (p : Test P A y) (q : Test P A z) : y=z := by
  obtain ⟨a,b,h,i,j⟩:=p
  obtain ⟨c,d,k,l,m⟩:=q
  have e : a*d=c*b := by
    apply Subtype.ext
    change (a:ps)*d=(c:ps)*b
    rw [i,l]
    ring
  have t:=congrArg P.read e
  rw [map_mul,map_mul,j,m] at t
  exact mul_right_cancel₀ (mul_ne_zero h k) (by linear_combination t)

lemma add (p : Test P A y) (q : Test P B z) : Test P (A+B) (y+z) := by
  obtain ⟨a,b,h,i,j⟩:=p
  obtain ⟨c,d,k,l,m⟩:=q
  refine ⟨a*d+c*b,b*d,by rw [map_mul];exact mul_ne_zero h k,?_,?_⟩
  · change (a:ps)*d+(c:ps)*b=(A+B)*(b*d)
    rw [i,l]
    ring
  rw [map_add,map_mul,map_mul,map_mul,j,m]
  ring

lemma mul (p : Test P A y) (q : Test P B z) : Test P (A*B) (y*z) := by
  obtain ⟨a,b,h,i,j⟩:=p
  obtain ⟨c,d,k,l,m⟩:=q
  refine ⟨a*c,b*d,by rw [map_mul];exact mul_ne_zero h k,?_,?_⟩
  · change (a:ps)*c=(A*B)*(b*d)
    rw [i,l]
    ring
  rw [map_mul,map_mul,j,m]
  ring

lemma over (p : Test P A y) (q : Test P B z) (h : z≠0)
    (w : A=B*C) : Test P C (y/z) := by
  obtain ⟨a,b,v,i,j⟩:=p
  obtain ⟨c,d,k,l,m⟩:=q
  refine ⟨a*d,b*c,by rw [map_mul,m];exact mul_ne_zero v (mul_ne_zero h k),?_,?_⟩
  · change (a:ps)*d=C*(b*c)
    rw [i,l,w]
    ring
  rw [map_mul,map_mul,j,m]
  field_simp

end Test

end Jetty
