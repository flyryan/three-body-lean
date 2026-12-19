module

public import Horizon.Down

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "dp" => DualNumber ps
open TrivSqZeroExt

lemma PairV.norm_inverse {f g : ℝ → V ℝ} {x y : V ps} {a : ps}
    (l : PairV f g (couple x y))
    (h : Head (fun t=>(len (f t))⁻¹) a) (k : Head (fun t=>(len (g t))⁻¹) a)
    (u : ∀ᶠ t in atTop,f t≠0) (v : ∀ᶠ t in atTop,g t≠0) :
    Twin (fun t=>(len (f t))⁻¹) (fun t=>(len (g t))⁻¹) (dual a (-a^3*(x ⬝ᵥ y))) := by
  obtain ⟨D,d⟩ := Twin.of_common h k
  have j {f : ℝ → V ℝ} (w : ∀ᶠ t in atTop,f t≠0) :
      ∀ᶠ t in atTop,(len (f t))⁻¹*(len (f t))⁻¹ * (f t ⬝ᵥ f t) - 1=0 := by
    filter_upwards [w] with t ht
    have p := (len_pos ht).ne'
    rw [←len_sq]
    field_simp
    ring
  have z := ((((d.mul d).mul (l.dot l)).sub (Twin.same (head_const 1))).zero (j u) (j v))
  have h₁ := congrArg fst z
  have h₂ := congrArg snd z
  simp only [fst_zero,snd_zero,fst_sub,snd_sub,fst_mul,DualNumber.snd_mul,couple_dot,
    couple_main,primal,tangent_part,sub_zero,map_one,dotProduct_comm y x] at h₁ h₂
  have m : D= -a^3*(x ⬝ᵥ y) := by
    apply mul_left_cancel₀ (show (2:ps)≠0 from by
      intro w
      have j' := congrArg PowerSeries.constantCoeff w
      rw [←one_add_one_eq_two,map_add,map_one,map_zero] at j'
      norm_num at j')
    linear_combination a*h₂ - 2*D*h₁
  rw [m] at d
  exact d

end Horizon
