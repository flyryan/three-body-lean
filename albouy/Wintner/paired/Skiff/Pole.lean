module

public import Skiff.Subtract

@[expose] public section
noncomputable section
namespace Skiff
open Set Filter Topology Four Tilt Harbor Ferry Brine
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
variable {n₀ n₁ : ℕ} {l r₀ r₁ : ℝ→ℝ}
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
open Horizon Polynomial

lemma order_zero {k : ℕ} (hk : 0<k) (x : Tendsto r atTop (𝓝 b))
    (d : ∀ᶠ t in atTop, HasDerivAt l (r t/t^k/t) t)
    (h : Tendsto l atTop (𝓝 a)) :
    Tendsto (fun t=>t^k*(l t-a)) atTop (𝓝 (-b/(k:ℝ))) := by
  obtain ⟨p,w,_⟩:=track_zero x
  have v:=w.raise hk d h
  have e:=primitive_eq k hk (p 0)
  have f:=v.origin v.value
  simp only [liftOp,zero_add] at f
  rw [f,derivative_C,zero_sub,w.origin x] at e
  have y:=congrArg (Polynomial.eval (0:ℝ)) e
  simp only [eval_neg,eval_mul,eval_C] at y
  convert v.value using 2
  simp only [liftOp, zero_add, w.origin x]
  field_simp
  linarith

variable (p : Duo c z w g f) (e : Compass c z w Z A)
include p e

lemma pace_limit :
    Tendsto (pace w) atTop (𝓝 ((ρ c)⁻¹ • (√(2*c) • Z))) := by
  refine (((scale p e).inv₀ (pos p.mass).ne').smul (e.velocity_vector.comp clock)).congr' ?_
  filter_upwards [clock.eventually p.pos,eventually_gt_atTop (0:ℝ)] with s h l
  exact (vector_eq z w h l).symm

lemma pull_limit
    (a : Tendsto (fun t=>t • (radius z t^2 • f t)) atTop (𝓝 (lead c^2 • A))) :
    Tendsto (pull f) atTop (𝓝 (ρ c^2 • A)) := by
  have b:=(((scale p e).pow 4).inv₀ (pow_ne_zero 4 (pos p.mass).ne')).smul (a.comp clock)
  have k:=pos p.mass
  rw [smul_smul,←standard p.mass,show (ρ c ^4)⁻¹ * (ρ c ^3)^2=ρ c^2 by field_simp] at b
  refine b.congr' ?_
  filter_upwards [clock.eventually p.pos,eventually_gt_atTop (0:ℝ)] with s h l
  simp only [Function.comp_apply,smul_smul,pull]
  rw [show unit z s ^ 4=(unit z s^2)^2 by ring,unit_sq]
  congr 1
  field_simp

lemma work_limit
    (a : Tendsto (pull f) atTop (𝓝 (ρ c^2 • A))) :
    Tendsto (work z w c) atTop (𝓝 (-6*√(2*c)*ρ c*(Z ⬝ᵥ A)/5)) := by
  have k : Tendsto (energy w (radius z) c) atTop (𝓝 0) := by
    refine (e.balance.div_atTop tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t l
    simp only [id_eq,mul_div_cancel_left₀ _ l.ne']
  have r:=order_zero (k:=5) (by decide) ((limit_dot (pace_limit p e) a).const_mul 6)
    (work_deriv p) (k.comp clock)
  simp only [sub_zero,smul_dotProduct,dotProduct_smul,smul_eq_mul] at r
  unfold work
  convert r using 2
  have:=pos p.mass
  push_cast
  field_simp

end Skiff
