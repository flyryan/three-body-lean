module

public import Oar.Frame

@[expose] public section
noncomputable section
namespace Oar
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
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a a₁ b₁ c d : ℝ} {k : ℝ}

open Sail

open Ridge
variable {g : Profile} {l j' i' o : ι}

namespace Mode

variable (p : Mode m u b L x y z k a c)
include p

lemma equation (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) (σ : Label → ι) :
    4*watch σ (angle u x) (angle u y) (predicted m u) (angle u y)+
      watch σ (angle u x) (angle u y) (inferred m u) (angle u y)-
      px*watch σ (angle (force m u) x) (angle u y) (inferred m u) (angle u y)=0 := by
  have c (i) : u i ⬝ᵥ z = u (σ 0) ⬝ᵥ z :=
    sub_eq_zero.mp ((sub_dotProduct _ _ _).symm.trans (p.plane _ _))
  obtain ⟨P,Q,U,H⟩ := tilted_zero s l e c x y σ
  have r₂ := ribbon_pair p.rate σ 0 1
  simp only [one_smul,zero_smul,zero_add,map_one,map_zero,mul_zero,sub_zero] at r₂
  simp only [slice,shared p.tilt σ,shared_sheet p.tilt,r₂,varied p.rate,cut_sum,cut_scale,
    map_zero,mul_zero,sub_zero,zero_smul,zero_add] at H
  rw [add_comm _ (cut σ (sheet (predicted m u) (col (angle u y)))),
    weighted_restrict,ribbon,tri_sub₁,tri_mul₁] at H
  unfold watch
  linear_combination H

lemma spread (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) (σ : Label → ι) :
    ∑ g∈bins m u,(Ridge.Oriented.residue m u σ x y g : ps)*invr g^5=0 := by
  have h := p.equation s l e σ
  rw [read_gather,show predicted m u=gather m u (fun g => invr g^3) from rfl,
    read_watch,read_watch,read_watch,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,
    ←Finset.sum_sub_distrib] at h
  refine (Finset.sum_congr rfl ?_).trans h
  intro g t
  rw [Ridge.Oriented.residue,form_head (branches s g t)]
  ring

lemma vanish (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) (σ : Label → ι)
    {g : Profile} (h : g∈bins m u) (w : mixed g) :
    let A := cut σ (rows m u g (angle u y))
    tri A (cut σ (angle u x)) (cut σ (angle u y))=0 ∧
      tri A (cut σ (angle (force m u) x)) (cut σ (angle u y))=0 := by
  obtain ⟨r,d₁,d₂⟩ := complex_root w
  have l' := isolate (f:=Ridge.Oriented.residue m u σ x y) (branches s) (by decide : 0<5)
    (p.spread s l e σ) h d₁ d₂
  exact numerator_kill d₁ d₂ l'


lemma vertical (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) : resolves m u L y := by
  intro g h w
  exact hold p.pitch.hY p.pitch.hX p.base fun σ=>(p.vanish s l e σ h w).1

end Mode

end Oar
