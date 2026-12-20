module

public import Moor.Join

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
def Blank (P:ps) (k:ℕ) := ∀ i<k,coef i P=0

lemma blank (P:ps) : Blank P 0:=fun _ h=>False.elim (Nat.not_lt_zero _ h)

lemma scalar (a:Blank P k) (B:ps) : coef k (B*P)=cc B*coef k P:=by
  rw [PowerSeries.coeff_mul,Finset.sum_eq_single_of_mem (0,k)
    (Finset.mem_antidiagonal.mpr (Nat.zero_add _))]
  · simp
  intro x m h
  have e:=Finset.mem_antidiagonal.mp m
  rw [a x.2 (by by_contra! t;exact h (Prod.ext (by dsimp;omega) (by dsimp;omega))),mul_zero]

structure Low (d p q t h:ℝ) : Prop where
  power : (d+2)*p= -3*t
  axis : (d+5)*q=3*p
  line : -2*p = -(10/9)*q+2*(t-h)

lemma Low.ratio {p q t h:ℝ} (a:Low j p q t h) :
    (j+2)*(j+5)*h=j*(j+4)*t:=by
  linear_combination (j+5-5/3)*a.power-(5/9)*(j+2)*a.axis+(j+2)*(j+5)/2*a.line

lemma Low.zero {p q t:ℝ} (a:Low j p q t 0) (e:0<j) : p=0 ∧ q=0 ∧ t=0:=by
  have y:t=0:=by
    apply (mul_eq_zero.mp (show j*(j+4)*t=0 by rw [←a.ratio,mul_zero])).resolve_left
    positivity
  have u:p=0:=by
    apply (mul_eq_zero.mp (show (j+2)*p=0 by rw [a.power,y,mul_zero])).resolve_left
    positivity
  refine ⟨u,?_,y⟩
  apply (mul_eq_zero.mp (show (j+5)*q=0 by rw [a.axis,u,mul_zero])).resolve_left
  positivity

lemma Shift.low (v:Shift n A B C₀ P Q T H) (r:Ray A (2/3) a)
    (s:Ray B 1 b) (u:Ray C₀ 1 c) (x:Blank P k) (y:Blank Q k) :
    Low (n+3*(k:ℝ)) (coef k P) (coef k Q) (coef k T) (coef k H):=by
  have a₁:=Quay.ray_zero r
  have b₁:=Quay.ray_zero s
  have c₁:=Quay.ray_zero u
  constructor
  · have e:=congrArg (coef k) v.power
    rw [δ_coeff,map_add,scalar x,map_add,map_sub,map_mul,map_ofNat,a₁,
      PowerSeries.constantCoeff_C] at e
    linarith
  · have e:=congrArg (coef k) v.angle
    rw [δ_coeff,map_sub,scalar y,map_add,map_add,map_one,map_mul,map_sub,map_ofNat,a₁,
      c₁,PowerSeries.constantCoeff_C] at e
    linarith
  have e:=congrArg (coef k) v.line
  rw [scalar x,map_add,scalar y,two_mul,map_add,map_sub] at e
  simp only [Jetty.gap,Jetty.first,map_ofNat,map_mul,map_pow,map_sub,a₁,b₁,c₁] at e
  linarith

end Moor
