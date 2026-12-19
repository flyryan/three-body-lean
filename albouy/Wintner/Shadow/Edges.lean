module

public import Shadow.Duo

@[expose] public section
noncomputable section
namespace Shadow
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c : ℝ} {k : ℝ}

open Sail

local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {q' v' : ℝ → Row ι ℝ} {b' : Row ι ℝ} {n : V ℝ}

namespace Duo
variable (d : Duo m I q v q' v' u b b')
include d

lemma pos (i : ι) : PairV (fun t => atScale q t i) (fun t => atScale q' t i)
    (couple (ribbon (u i) (force m u i)) (constV (b i-b' i))) := by
  intro j
  refine ⟨Sail.vector d.first _ _,Sail.vector d.second _ _,(d.transfer i j).1.congr ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t e
  rw [scaled,scaled,←sub_div,mul_div_cancel₀ _ e.ne']

lemma vel (i : ι) :
    PairV (fun t => v t i) (fun t => v' t i) (couple (constV (u i)) 0) :=
  fun j => ⟨d.first.speed _ _,d.second.speed _ _,(d.transfer i j).2⟩



lemma pair_pos (i j : ι) :
    PairV (fun t => atScale q t j-atScale q t i) (fun t => atScale q' t j-atScale q' t i)
      (couple (ribbon (pairs u i j) (pairs (force m u) i j))
        (constV (pairs b i j-pairs b' i j))) := by
  convert (d.pos j).sub (d.pos i) using 1
  funext k
  apply TrivSqZeroExt.ext <;>
    simp only [pairs,couple,fst_sub,snd_sub,ribbon,constV,Pi.sub_apply,Pi.smul_apply,
      primal,tangent_part,map_sub,smul_eq_mul] <;> ring

lemma pair_vel (i j : ι) :
    PairV (fun t => v t j-v t i) (fun t => v' t j-v' t i) (couple (constV (pairs u i j)) 0) := by
  convert (d.vel j).sub (d.vel i) using 1
  funext k
  apply TrivSqZeroExt.ext <;> simp [couple,pairs,constV]

lemma pair_inv (i j : ι) :
    let a := pc (len (pairs u i j))⁻¹ * invr (chart m u i j)
    Twin (fun t => (len (atScale q t j-atScale q t i))⁻¹)
      (fun t => (len (atScale q' t j-atScale q' t i))⁻¹)
      (dual a (-a^3*(ribbon (pairs u i j) (pairs (force m u) i j) ⬝ᵥ
        constV (pairs b i j-pairs b' i j)))) := by
  intro a
  by_cases h : j=i
  · subst j
    have z : len (0:V ℝ)=0 := by simp [len,root_real]
    simpa only [a,pairs,sub_self,z,inv_zero,map_zero,zero_mul,
      zero_pow (by decide : 3≠0),neg_zero] using Twin.same (head_const 0)
  have v₀ := sub_ne_zero.mpr (d.first.away j i h)
  apply (d.pair_pos i j).norm_inverse (Sail.expect d.first i j).2 (Sail.expect d.second i j).2
  · exact ((tendsto_pi_nhds.mp d.first.limit j).sub
      (tendsto_pi_nhds.mp d.first.limit i)).eventually_ne v₀
  exact ((tendsto_pi_nhds.mp d.second.limit j).sub
    (tendsto_pi_nhds.mp d.second.limit i)).eventually_ne v₀
end Duo

end Shadow
