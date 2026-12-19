module

public import Sail.Section

@[expose] public section
noncomputable section
namespace Sail
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle interaction
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ}

namespace Pitch
variable (p : Pitch m u L x y z a b₁ c d)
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
  refine ⟨c,d-a,-b₁,fun h=>p.tilt h.1,?_⟩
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
    (p.hX.both p.hY p.second) (fun g _ _=>p.single g) p.radial r j e

end Pitch

end Sail
