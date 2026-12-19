module

public import Loom.Given

@[expose] public section
noncomputable section
namespace Loom
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
open Sail
local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {g : Profile} {n : V ℝ}
open Shadow
open Ridge
variable {L : Grid ι} {k a : ℝ} {h : Profile} {W : Row ι ℝ} {Z : ι→ℝ}

open Wake
variable {P : ι→ι→ℝ} {T : ι→ℝ}

def angleTag (a k d : ℝ) : Profile :=
  (-(a*d^2+k)/(d^2+1),((a*d)^2+k^2)/(d^2+1))

lemma angle_mixed {d : ℝ} (e : a≠k) : mixed (angleTag a k d) ↔ d≠0 := by
  simp only [mixed,angleTag,div_pow]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have id : ((a*d)^2+k^2)*(d^2+1)^2 - (-(a*d^2+k))^2*(d^2+1)=
      ((a-k)*d)^2*(d^2+1) := by ring
  constructor
  · rintro w rfl
    simp at w
  · intro hd
    apply sub_pos.mp
    rw [id]
    exact mul_pos (sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr e) hd)) (by positivity)

lemma tag_from {d : ℝ} (f : s≠0) (w : |r|/|s|=d) :
    signature a 0 0 k r s=angleTag a k d := by
  have t : r^2=d^2*s^2 := by
    rw [←sq_abs r, (div_eq_iff (abs_ne_zero.mpr f)).mp w,mul_pow,sq_abs]
  unfold signature angleTag
  simp only [zero_mul,add_zero,zero_add,mul_assoc a,mul_assoc k,mul_pow,
    ←sq,t]
  ext <;> dsimp <;> field_simp

lemma tag_force {d : ℝ} (e : a≠k) (h : 0<r^2+s^2) (p : 0≤d)
    (t : signature a 0 0 k r s=angleTag a k d) : s≠0 ∧ |r|/|s|=d := by
  have g := congrArg Prod.fst t
  simp only [signature,angleTag,zero_mul,add_zero,zero_add] at g
  rw [div_eq_div_iff h.ne' (by positivity : d^2+1≠0)] at g
  have z : r^2=d^2*s^2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr e)
    linear_combination -g
  have c : s≠0 := by
    rintro rfl
    rw [z] at h
    simp at h
  refine ⟨c,(div_eq_iff (abs_ne_zero.mpr c)).mpr ?_⟩
  exact (sq_eq_sq₀ (abs_nonneg r) (mul_nonneg p (abs_nonneg s))).mp
    (by rw [sq_abs,mul_pow,sq_abs,z])

end Loom
