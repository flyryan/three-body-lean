module

public import Jetty.Read

@[expose] public section
noncomputable section
namespace Jetty
open Set Filter Topology Horizon Brine
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "coef" => (PowerSeries.coeff (R:=ℝ))
variable {f g h k : ℝ→ℝ} {A B C E F K H : ps} {x a b c : ℝ}
def gap (a k:ps) := 6*(a-k)
def first (a k l:ps) := gap a k*(l-a)-a^2
def bend (a k:ps) := 2*a^2*(7*a^2-21*a*k+12*k^2)
def boost (a k l:ps) := gap a k-9*a^2+6*k^2+gap a k*(2-2*a)+first a k l

structure Coefficients (a k l:ps) : Prop where
  radial : 2*δ a=2*a-3*a^2
  along : δ k=k-k^2
  transverse : δ l=l-l^2

structure Coasting (a k l p h T H:ps) : Prop extends Coefficients a k l where
  balance : gap a k*p=first a k l*h+2*(T-H)
  speed : δ p=(2-2*a)*p+T
  axis : δ h=(1+2*(l-a))*h-p

lemma δ_const (n:ℕ) : δ (n:ps)=0 := by
  simpa only [map_natCast] using δ_fixed (n:ℝ)

lemma δ_times (n:ℕ) (A:ps) : δ ((n:ps)*A)=(n:ps)*δ A := by
  rw [δ_mul,δ_const,zero_mul,zero_add]

lemma δ_square (A:ps) : δ (A^2)=2*A*δ A := by rw [sq,δ_mul]; ring

variable {a₁ k₁ l₁ p h₁ t₁ t₂:ps}

lemma Coefficients.d_gap (e : Coefficients a₁ k₁ l₁) :
    δ (gap a₁ k₁)=gap a₁ k₁-9*a₁^2+6*k₁^2 := by
  unfold gap
  rw [show (6:ps)=↑(6:ℕ) by norm_num,δ_times,δ_sub,e.along]
  push_cast
  linear_combination 3*e.radial

lemma Coefficients.d_first (e : Coefficients a₁ k₁ l₁) :
    δ (first a₁ k₁ l₁)=
      (gap a₁ k₁-9*a₁^2+6*k₁^2)*(l₁-a₁)+gap a₁ k₁*(l₁-l₁^2-a₁)
      +9*(a₁-k₁)*a₁^2-a₁*(2*a₁-3*a₁^2) := by
  rw [first,δ_sub,δ_mul,e.d_gap,δ_sub,e.transverse,δ_square]
  unfold gap
  linear_combination (-(3*(a₁-k₁))-a₁)*e.radial

end Jetty
