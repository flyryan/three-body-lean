module

public import Dune.Momentum

@[expose] public section
noncomputable section
namespace Dune
open Set Filter Topology Four Tilt Harbor Ferry Brine
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
variable {n₀ n₁ : ℕ} {l r₀ r₁ : ℝ→ℝ}
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {D P Q R E : V ℝ} {l₁ l₂ : ℝ}
variable {k h₀ : ι} {e g₀ : Stern.Edge}
open Skiff Horizon Jetty
variable {ξ η : V ps} {α β γ : ps}
variable {f₀ : ℝ→V ℝ}
variable {N₁ : V ℝ}
local notation "cc" => (PowerSeries.constantCoeff (R:=ℝ))

lemma root_cast {a b c:ℝ} (h:0<a) (e:a* (2/3)=b) (s:(pc a+pc c*px)*α=pc b) :
    Ray α (2/3) (c/a) := by
  apply mul_left_cancel₀ (show pc a≠0 by simpa using h.ne')
  rw [←mul_assoc,mul_add,mul_one,←mul_assoc,←map_mul,mul_div_cancel₀ _ h.ne',←map_mul,e,s]

lemma pulse (p:Duo c z w f₀ f) : ∀ᶠ s in atTop,(Skiff.unit z s^3)^2*bind c z s=c := by
  filter_upwards [clock.eventually p.pos,eventually_gt_atTop (0:ℝ)] with s e y
  rw [←pow_mul,Nat.mul_comm,pow_mul,unit_sq,bind]
  field_simp

lemma density (h:0<c) (n:cc β≠0) (e:β*α=pc (√(2*c))) (w:β^2*γ=pc c) :
    γ=pc (1/2)*α^2 := by
  have u:β≠0:=fun a=>n (by rw [a,map_zero])
  have i : 0≤2*c:=by positivity
  apply mul_left_cancel₀ (pow_ne_zero 2 u)
  rw [w,mul_left_comm,←mul_pow,e,←map_pow,Real.sq_sqrt i,←map_mul]
  congr 1;ring

theorem Look.radius_data (p:Look c z w f₀ f Z W N A) :
    ∃ α d,Ray α (2/3) d ∧ Read (Quay.radial (twig c z w f Z W N)) α ∧
      Read (bind c z) (pc (1/2)*α^2) := by
  have a:=p.toBinary.stretch
  have b:=a.mul p.line_read
  rw [mul_one] at b
  have n:cc (pc (lead c)+pc (Skiff.slope c Z A)*px)≠0:=by simpa using (lead_pos p.mass).ne'
  obtain ⟨R,t,e⟩:=Quay.solve b n p.velocity p.position
  obtain ⟨L,y,w⟩:=Quay.solve (a.pow 2) (by rw [map_pow];exact pow_ne_zero _ n)
    (Brine.fixed c) (pulse p.toDuo)
  rw [density p.mass n e w] at y
  exact ⟨R,_,root_cast (lead_pos p.mass) (by unfold lead;ring) e,t,y⟩

end Dune
