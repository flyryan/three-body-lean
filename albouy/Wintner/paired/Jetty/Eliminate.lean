module

public import Jetty.Relations

@[expose] public section
noncomputable section
namespace Jetty
open Set Filter Topology Horizon Brine
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "coef" => (PowerSeries.coeff (R:=ℝ))
variable {f g h k : ℝ→ℝ} {A B C E F K H : ps} {x a b c : ℝ}
variable {a₁ k₁ l₁ p h₁ t₁ t₂:ps}

lemma two_delta (v:ps) : δ (2*v)=2*δ v := by
  simpa only [Nat.cast_ofNat] using δ_times 2 v

lemma Coefficients.bending (e : Coefficients a₁ k₁ l₁) :
    bend a₁ k₁=gap a₁ k₁*(δ (first a₁ k₁ l₁)+(1+2*(l₁-a₁))*first a₁ k₁ l₁)-
       boost a₁ k₁ l₁*first a₁ k₁ l₁ := by
  rw [e.d_first]
  unfold bend boost first gap
  ring

lemma Coasting.eliminate (e : Coasting a₁ k₁ l₁ p h₁ t₁ t₂) :
    bend a₁ k₁*h₁=gap a₁ k₁^2*t₁+boost a₁ k₁ l₁*(2*(t₁-t₂))-
      gap a₁ k₁*δ (2*(t₁-t₂)) := by
  have j:=congrArg δ e.balance
  rw [δ_mul,δ_add,δ_mul,e.d_gap,e.speed,e.axis] at j
  rw [e.bending]
  have v:=congrArg (fun t=>boost a₁ k₁ l₁*t) e.balance
  dsimp only [boost] at v ⊢
  linear_combination -(gap a₁ k₁)*j + v

end Jetty
