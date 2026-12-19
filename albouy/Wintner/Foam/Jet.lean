module

public import Foam.Source
public import Shadow.Rule

@[expose] public section
noncomputable section
namespace Foam
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding grav angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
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

structure Visit (m : ι → ℝ) (I : Set ℝ) (q v : ℝ → Row ι ℝ)
    (u b : Row ι ℝ) (g : Profile) : Prop where
  first : Separate m I q v u
  base : Gives m q u b
  flat : ∀ᶠ t in atTop,leanOn (q t)
  test : Badge g

namespace Visit
variable (d : Visit m I q v u b g)
include d

local notation "D" => dye m u g

lemma pos (i : ι) : JetV (denom g) (fun t => atScale q t i)
    (couple (ribbon (u i) (force m u i)) (constV (D i))) := by
  intro j
  simp only [scaled]
  exact (channel d.test (d.first.slope_at i j)
    (by simpa only [scaled,mul_comm px] using d.first.lead i j) (Shadow.force_lead d.first i j)
    (signal d.test d.first i j)).1

lemma vel (i : ι) :
    JetV (denom g) (fun t => v t i) (couple (constV (u i)) 0) := by
  intro j
  exact (channel d.test (d.first.slope_at i j)
    (by simpa only [scaled,mul_comm px] using d.first.lead i j) (Shadow.force_lead d.first i j)
    (signal d.test d.first i j)).2

lemma pair_pos (i j : ι) :
    JetV (denom g) (fun t => atScale q t j-atScale q t i)
      (couple (ribbon (pairs u i j) (pairs (force m u) i j))
        (constV (pairs D i j))) := by
  convert (d.pos j).sub (d.pos i) using 1
  funext k
  apply TrivSqZeroExt.ext <;>
    simp only [pairs,couple,fst_sub,snd_sub,ribbon,constV,Pi.sub_apply,Pi.smul_apply,
      primal,tangent_part,map_sub,smul_eq_mul]
  ring

lemma pair_vel (i j : ι) :
    JetV (denom g) (fun t => v t j-v t i) (couple (constV (pairs u i j)) 0) := by
  convert (d.vel j).sub (d.vel i) using 1
  funext k
  apply TrivSqZeroExt.ext <;> simp [couple,pairs,constV]

lemma pair_inv (i j : ι) :
    let a := pc (len (pairs u i j))⁻¹ * invr (chart m u i j)
    Lifted (denom g) (fun t => (len (atScale q t j-atScale q t i))⁻¹)
      (dual a (-a^3*(ribbon (pairs u i j) (pairs (force m u) i j) ⬝ᵥ
        constV (pairs D i j)))) := by
  intro a
  by_cases h : j=i
  · subst j
    have z : len (0:V ℝ)=0 := by simp [len,root_real]
    simpa only [a,pairs,sub_self,z,inv_zero,map_zero,zero_mul,
      zero_pow (by decide : 3≠0),neg_zero] using Lifted.fixed (denom g) 0
  have v₀ := sub_ne_zero.mpr (d.first.away j i h)
  have n := ((tendsto_pi_nhds.mp d.first.limit j).sub
      (tendsto_pi_nhds.mp d.first.limit i)).eventually_ne v₀
  exact (d.pair_pos i j).root n (Sail.expect d.first i j).2
    ((qC _).pack.mul (reciprocal (Sail.expect d.first i j).1).pack)
end Visit

end Foam
