module

public import Skiff.Study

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
section

variable (p : Duo c z w g f) (e : Compass c z w Z A)
  (k : ∀ n, Step z w n) (reg : ∀ n,Grid n (pull f))
include p e k reg

lemma enhanced_all : All (fun s=>s^3*(α z w s-√(2*c))) :=
  fun n=>enhanced p e (k n).size (k n).rate (k n).direction (reg n)

theorem radial_read : ∃ b:ℝ, Read (fun s=>unit z s^3)
    (pc (lead c) + pc b * px) := by
  have r : All (load z w c):=fun n=>(track_const _ _).mul (enhanced_all p e k reg n)
  obtain ⟨b,l⟩:=(r 0).limit
  exact ⟨b,r.resonant l (lamp p)⟩

lemma alpha_read : Read (α z w) (pc (√(2*c))) := by
  have b:=(enhanced_all p e k reg).delay.add (Brine.fixed (√(2*c)))
  rw [zero_add] at b
  refine b.congr ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s h
  rw [mul_div_cancel_left₀ _ (by positivity),sub_add_cancel]

lemma arm_grid (n:ℕ) : Grid n (arm z w) :=
  keep_arm p e (k n).size (k n).direction (reg n)

theorem vector_read : Tops (axis z) (fun j=>pc (Z j)) := by
  intro j
  have d:=tendsto_pi_nhds.mp (e.bearing.comp clock) j
  exact All.damped (fun n=>((track_const n 3).div ((k n).size.pow 4)
    ((scale p e).pow 4) (pow_ne_zero 4 (pos p.mass).ne')).mul
    (((arm_grid p e k reg n).cross (k n).direction) j)) (ray_deriv p j) d (by decide)

theorem velocity_read : Tops (speed z w) (fun j=>pc (√(2*c) * Z j)) := by
  intro j
  have d : All (fun s=>(((unit z s)⁻¹ • arm z w s) ⨯₃ axis z s) j) :=
    fun n=>(((arm_grid p e k reg n).smul
      ((k n).size.inverse (scale p e) (pos p.mass).ne')).cross (k n).direction) j
  have b:=((alpha_read p e k reg).mul (vector_read p e k reg j)).add d.delay
  rw [add_zero,←map_mul] at b
  refine b.congr ?_
  filter_upwards [clock.eventually p.pos,eventually_gt_atTop (0:ℝ)] with s h t
  rw [radial_vector w h t]
  simp only [map_smul, LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    ←div_eq_inv_mul]

end

end Skiff
