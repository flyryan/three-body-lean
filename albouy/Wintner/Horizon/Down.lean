module

public import Horizon.Obstruction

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

lemma Head.unshift {f : ℝ → ℝ} (a : Head f 0) : Full (fun t => t*f t) := by
  intro n
  obtain ⟨p,fp,k⟩ := a (n+1)
  refine ⟨fun i => p (i+1),?_,?_⟩
  · intro i hi
    have j := fp.degree (i+1) (by omega)
    apply Nat.le_of_lt_succ
    apply lt_of_le_of_ne j
    intro t
    have y : (p (i+1)).leadingCoeff=0 := by
      rw [←coeff_natDegree,t,k _ (by omega),map_zero]
    rw [leadingCoeff_eq_zero.mp y,natDegree_zero] at t
    omega
  have l : Tendsto f atTop (𝓝 0) := by simpa using a.lim
  refine Tendsto.congr' ?_ fp.rem
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have e : cut p (n+1) t=cut (fun i=>p (i+1)) n t/t := by
    rw [cut,Finset.sum_range_succ',cut,Finset.sum_div]
    simp [fp.origin l,pow_succ,div_div]
  rw [e,pow_succ]
  field_simp

lemma Twin.of_common {f g : ℝ → ℝ} {a : ps} (l : Head f a) (r : Head g a) :
    ∃ D,Twin f g (dual a D) := by
  obtain ⟨D,c⟩ := Head.exists_head (l.cancel r).unshift
  exact ⟨D,l,r,c⟩

lemma Twin.pow {f g : ℝ → ℝ} {a : dp} (l : Twin f g a) (n : ℕ) :
    Twin (fun t=>f t^n) (fun t=>g t^n) (a^n) := by
  induction n with
  | zero => simpa using Twin.nat 1
  | succ n ih => simpa only [pow_succ] using ih.mul l

lemma couple_main (x a y b : V ps) :
    (couple x a ⬝ᵥ couple y b).fst=x ⬝ᵥ y := by
  simp only [Matrix.vec3_dotProduct,couple,fst_add,fst_mul,primal]

end Horizon
