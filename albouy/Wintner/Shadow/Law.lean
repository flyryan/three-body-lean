module

public import Shadow.Defect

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
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {b₁ c : ℝ} {k : ℝ}

open Sail

local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {q' v' : ℝ → Row ι ℝ} {b' : Row ι ℝ} {n : V ℝ}

open Ridge
variable {τ : Equiv.Perm ι} (p : Crown.Frame m u b x y z k)
variable (a : Crown.Pairing m u x y k τ)

namespace Motion
variable (o : ι)
local notation "B" => mirrorOf τ x b o
local notation "D" => angle (b-B) x
include p a

local notation "T" => tall m u y
local notation "Y₀" => angle u y
local notation "X₀" => angle u x
local notation "Z₀" => offset m u x k
local notation "hit" => Hit X₀ T Z₀
variable {g : Profile}

lemma signed (d : Duo m I q v q' v' u b B) :
    Crown.Test X₀ T Z₀ (load m D) twist := by
  refine ⟨supported a.twin (odd p a o),?_,?_,?_⟩
  · intro a b c; simp [twist]
  · intro a b c j l
    have z := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg a)
      (sq_pos_of_ne_zero j))
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero z.ne')) j) l
  intro i j h r s
  have c := p.chart d.first d.base d.flat
  obtain ⟨t₁,t₂⟩ := gone c a.twin d.first.run.mass (odd p a o) h
  by_cases w : ∃ i j,hit r s i j
  · obtain ⟨c₀,j₀,t⟩ := w
    have n := linear p a o d (tagged m u c₀ j₀) ((p.split d.first.away c₀ j₀).mpr
      ⟨t.height,t.side⟩)
    obtain ⟨k',z⟩ := rescale n d.first.run.mass
    rw [read_gradient p d.first.away t i t₁,read_gradient p d.first.away t j t₂,z,z,←mul_add]
    change k'*(T i+T j)=0
    rw [h.north,add_neg_cancel,mul_zero]
  push Not at w
  simp [Crown.shell,Crown.atom,w]

lemma intercept (d : Duo m I q v q' v' u b B) : Linked τ x false b := by
  have c := p.chart d.first d.base d.flat
  obtain ⟨r,s,e⟩ := Ridge.choose c
  obtain ⟨i,h⟩ := a.zero
  apply final_link p a o d
  intro j
  obtain ⟨l,t⟩ := (signed p a o d).all c e h j
  exact (gone c a.twin d.first.run.mass (odd p a o) t).1

lemma symmetry (s : Separate m I q v u) (h : ∀ᶠ t in atTop,leanOn (q t))
    (l : Gives m q u b) :
    ∀ t∈I,Linked τ x false (q t) ∧ Linked τ x false (v t) := by
  obtain ⟨o,_⟩ := a.zero
  obtain ⟨_,_,d⟩ := trajectory p a o s h l
  exact s.symmetric l o a.mass (a.link p) (intercept p a o d)

end Motion

end Shadow
