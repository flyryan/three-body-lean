module

public import Ridge.Mix

@[expose] public section
noncomputable section
namespace Ridge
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
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ} {k : ℝ}

open Sail

def Linear (Y Z : ι → ℝ) :=
  ∃ d : ℝ,∀ i j,Z i-Z j=d*(Y i-Y j)

omit [Fintype ι] in
lemma triangle {A : ι → ℝ} (w : tri (cut σ X) (cut σ Y) (cut σ A) ≠ 0) :
    ∃ o i j,area o i j X Y≠0 := by
  by_contra! h
  apply w
  have z : pick (σ 0) (σ 1) (σ 2) (σ 3)=σ := by funext i;fin_cases i <;> rfl
  rw [←cycle,←z,Beam.determinant,h,h,h]
  ring

omit [Fintype ι] in
lemma rank {A : ι → ℝ} (w : tri (cut σ X) (cut σ Y) (cut σ A)≠0)
    (v : ∀ t : Label→ι,tri (cut t Z) (cut t X) (cut t Y)=0)
    (b : tri (cut σ Z) (cut σ A) (cut σ Y)=0) : Linear Y Z := by
  obtain ⟨o,i,j,s⟩ := triangle w
  obtain ⟨l,r⟩ := own s
  obtain ⟨a,c,g⟩ := l.join r (hold l r s v) s
  rw [g.read,tri_add₁,tri_mul₁,tri_mul₁,diag2,mul_zero,add_zero,anti] at b
  have e := (mul_eq_zero.mp b).resolve_right (neg_ne_zero.mpr w)
  exact ⟨c,fun i j=> by rw [g i j,e,zero_mul,zero_add]⟩


namespace Oriented
variable (p : Oriented m u b x y z k)
include p

lemma linear (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) {g : Profile} (h : g∈bins m u) (w : mixed g) :
    Linear (angle u y) (rows m u g (angle u y)) := by
  obtain ⟨σ,a⟩ := p.out
  exact rank a (fun t => (p.vanish s l e t h w).1) (p.vanish s l e σ h w).2
end Oriented

end Ridge
