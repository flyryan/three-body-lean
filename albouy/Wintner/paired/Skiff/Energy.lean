module

public import Skiff.Path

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
lemma alpha_eq (z w : ℝ→V ℝ) (s:ℝ) :
    α z w s=√(radius z (s^3))*radial z w (s^3) := by
  rw [α,axis,speed,direction,ray,drift,radial,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,div_eq_mul_inv]
  ring

lemma alpha_lim (e : Compass c z w Z A) :
    Tendsto (α z w) atTop (𝓝 (√(2*c))) := by
  have y:=limit_dot (e.bearing.comp clock) (e.velocity_vector.comp clock)
  rw [dotProduct_smul,e.unit,smul_eq_mul,mul_one] at y
  exact y

lemma arm_sq (w : ℝ→V ℝ) {s:ℝ} (a : 0<radius z (s^3)) (h : 0<s) :
    arm z w s ⬝ᵥ arm z w s=unit z s^2*(s^3)^2*turn z w (s^3) := by
  rw [arm_eq w a h,unit_turn,turn]
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

lemma energy_identity (c : ℝ) (w : ℝ→V ℝ) {s:ℝ} (a : 0<radius z (s^3)) (h : 0<s) :
    s^3*(α z w s^2-2*c)=unit z s^2*work z w c s-
      (arm z w s ⬝ᵥ arm z w s)/(unit z s^2)/s^3 := by
  rw [arm_sq w a h,turn_eq w a,alpha_eq,mul_pow,Real.sq_sqrt a.le,unit_sq,work,energy]
  field_simp
  ring

lemma enhanced (p : Duo c z w g f) (e : Compass c z w Z A)
    (u : Track n₀ (unit z)) (d : Grid n₀ (speed z w))
    (r : Grid n₀ (axis z)) (a : Grid n₀ (pull f)) :
    Track n₀ (fun s=>s^3*(α z w s-√(2*c))) := by
  have j:=keep_arm p e u r a
  have h:=keep_work p e u d a
  have b:=Real.sqrt_pos.mpr (mul_pos (by norm_num : (0:ℝ)<2) p.mass)
  have l:=((j.dot j).div (u.pow 2) ((scale p e).pow 2) (pow_ne_zero _ (pos p.mass).ne'))
  have q:=(r.dot d).add (track_const _ (√(2*c)))
  refine ((((u.pow 2).mul h).sub (l.delay.down (by omega))).div q
    ((alpha_lim e).add_const _) (add_pos b b).ne').congr ?_
  filter_upwards [clock.eventually p.pos,eventually_gt_atTop (0:ℝ),
    (alpha_lim e).eventually (lt_mem_nhds b)] with s l y o
  change 0<α z w s at o
  rw [←energy_identity c w l y]
  change _/(α z w s+√(2*c))=_
  rw [div_eq_iff (add_pos o b).ne']
  have k:=Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ)≤2) p.mass.le)
  linear_combination s^3*k

end Skiff
