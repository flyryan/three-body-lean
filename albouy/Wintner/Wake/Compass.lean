module

public import Wake.Deck

@[expose] public section
noncomputable section
namespace Wake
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


namespace Deck
variable (p : Deck m u b L x y z k a)
include p

lemma single (g : Profile) :
    cone (oneBin m u g) (angle u x) (angle u y) := by
  refine ⟨_,_,_,p.quadratic g.1,?_⟩
  intro i j h
  change tag m u i j=g at h
  subst g
  rcases eq_or_ne j i with e | e
  · subst j; simp
  have v := dot_pos (sub_ne_zero.mpr (p.disjoint j i e))
  have l := div_mul_cancel₀ (-((force m u j-force m u i) ⬝ᵥ (u j-u i))) v.ne'
  dsimp only [tag,profile]
  obtain ⟨r,s,_⟩ := p.norms i j
  rw [r,s] at l ⊢
  linear_combination l

lemma radial : cone (straightBin m u) (angle u x) (angle u y) := by
  refine ⟨0,k-a,0,fun h=>p.distinct (sub_eq_zero.mp h.2.1).symm,?_⟩
  intro i j h
  rcases eq_or_ne j i with e | e
  · subst j; simp
  have v := dot_pos (sub_ne_zero.mpr (p.disjoint j i e))
  have l := le_of_not_gt h
  dsimp only [tag,profile] at l
  rw [div_pow,neg_sq] at l
  have k := (div_le_div_iff₀ v (pow_pos v 2)).mp l
  rw [sq,←mul_assoc] at k
  have u₀ := (mul_le_mul_iff_left₀ v).mp k
  obtain ⟨r,s,q⟩ := p.norms i j
  rw [r,s,q] at u₀
  apply eq_zero_of_pow_eq_zero (n:=2)
  apply le_antisymm _ (sq_nonneg _)
  linear_combination u₀

theorem closed (r : resolves m u L x) (j : resolves m u L y) (e : L.res W=0) :
    L.res (force m W)=0 :=
  compatible p.disjoint p.fit p.hX p.hY p.base (p.hX.both p.hY p.first)
    (p.hX.both p.hY p.rate) (fun g _ _=>p.single g) p.radial r j e

lemma equation (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) (σ : Label → ι) :
    4*watch σ (angle u x) (angle u y) (predicted m u) (angle u y)+
      watch σ (angle u x) (angle u y) (inferred m u) (angle u y)-
      px*watch σ (angle (force m u) x) (angle u y) (inferred m u) (angle u y)=0 := by
  have c (i) : u i ⬝ᵥ z = u (σ 0) ⬝ᵥ z :=
    sub_eq_zero.mp ((sub_dotProduct _ _ _).symm.trans (p.flat _ _))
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
  exact hold p.hX p.hY p.base fun σ=>(p.vanish s l e σ h w).1


end Deck

end Wake
