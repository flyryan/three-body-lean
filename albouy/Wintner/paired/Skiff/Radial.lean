module

public import Skiff.Pole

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
def slope (c:ℝ) (Z A:V ℝ) := -(27/10)*lead c*(Z ⬝ᵥ A)

variable (p : Duo c z w g f) (e : Compass c z w Z A)
  (reg : Tendsto (fun t=>t • (radius z t^2 • f t)) atTop (𝓝 (lead c^2 • A)))
include p e reg

lemma load_limit : Tendsto (load z w c) atTop (𝓝 (slope c Z A)) := by
  have j : Tendsto (arm z w) atTop (𝓝 (ρ c • late_spin c Z A)) := by
    refine ((scale p e).smul (e.impulse.comp clock)).congr' ?_
    filter_upwards [clock.eventually p.pos,eventually_gt_atTop (0:ℝ)] with s h l
    exact (arm_eq w h l).symm
  have k:=scale p e
  have l:=((limit_dot j j).div (k.pow 2) (pow_ne_zero _ (pos p.mass).ne')).div_atTop
    (tendsto_pow_atTop (α:=ℝ) (show 3≠0 by decide))
  have b:=Real.sqrt_pos.mpr (mul_pos (by norm_num : (0:ℝ)<2) p.mass)
  have x:=((((k.pow 2).mul (work_limit p e (pull_limit p e reg))).sub l).div
    ((alpha_lim e).add_const _) (add_pos b b).ne').const_mul (9/2)
  rw [show 9/2*((ρ c^2*(-6*√(2*c)*ρ c*(Z ⬝ᵥ A)/5)-0)/(√(2*c)+√(2*c)))
    =slope c Z A by rw [slope,←standard p.mass];field_simp;ring] at x
  refine x.congr' ?_
  filter_upwards [clock.eventually p.pos,eventually_gt_atTop (0:ℝ),
    (alpha_lim e).eventually (lt_mem_nhds b)] with s h y o
  change 0<α z w s at o
  simp only [Pi.div_apply]
  rw [←energy_identity c w h y,load]
  congr 1
  rw [div_eq_iff (add_pos o b).ne']
  have k:=Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ)≤2) p.mass.le)
  linear_combination s^3*k

theorem cubic (k : ∀ n, Step z w n) (a : ∀ n,Grid n (pull f)) :
    Read (fun s=>unit z s^3) (pc (lead c) + pc (slope c Z A) * px) :=
  All.resonant (f:=load z w c)
    (fun n=>(track_const _ _).mul (enhanced_all p e k a n))
    (load_limit p e reg) (lamp p)

end Skiff
