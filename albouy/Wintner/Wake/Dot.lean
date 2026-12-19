module

public import Wake.Compass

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

lemma rise (i j : ι) :
    ((tag m u i j).1+a)*len (u j-u i)^2 =
      (a-k)*(angle u y j-angle u y i)^2 := by
  rcases eq_or_ne j i with r|r
  · subst j; rw [len_sq]; simp
  have v := dot_pos (sub_ne_zero.mpr (p.disjoint j i r))
  rw [tag,profile,add_mul,len_sq,div_mul_cancel₀ _ v.ne']
  obtain ⟨l,e,_⟩ := p.norms i j
  rw [l,e]
  ring

lemma offset_ne (w : g∈bins m u) (c : mixed g) : g.1+a≠0 := by
  obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp w
  change mixed (tag m u i j) at c
  have v : j≠i := by
    rintro rfl
    simp [mixed,tag,profile] at c
  have t := dot_pos (sub_ne_zero.mpr (p.disjoint j i v))
  intro l
  have z := p.rise i j
  rw [l,zero_mul] at z
  have e := (mul_eq_zero.mp z.symm).resolve_left (sub_ne_zero.mpr p.distinct)
  have e' := eq_zero_of_pow_eq_zero e
  change (tag m u i j).1^2<(tag m u i j).2 at c
  rw [show (tag m u i j).1 = -a by linear_combination l,neg_sq] at c
  change a^2<_/_ at c
  have h := (lt_div_iff₀ t).mp c
  obtain ⟨j₁,_,j₂⟩ := p.norms i j
  rw [j₁,j₂,e'] at h
  linarith

lemma paired (W : Row ι ℝ) (i j : ι) :
    (a*Shadow.pivot u W i j-Shadow.pivot (force m u) W i j)*(angle u y j-angle u y i) =
      ((tag m u i j).1+a)*len (u j-u i)^2*(angle W y j-angle W y i) := by
  have v : (force m u j-force m u i) ⬝ᵥ z=0 := by rw [sub_dotProduct,p.normal,p.normal,sub_self]
  have A := p.first j i
  have B := p.rate j i
  rw [p.rise]
  simp only [Shadow.pivot,Sail.pairs]
  rw [split_dot p.axes (g:=W j-W i) (p.flat j i),split_dot p.axes (g:=W j-W i) v]
  simp only [sub_dotProduct,angle] at A B ⊢
  rw [A,B]
  ring

end Deck

end Wake
