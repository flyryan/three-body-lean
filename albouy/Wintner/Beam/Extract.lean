module

public import Beam.Groups
public import Beam.Poles

@[expose] public section
noncomputable section
namespace Beam
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}

variable {k : ι → ι → ℝ}

lemma origin (s : Separate m I q v u) (l : Gives m q u b)
    (h : ∀ᶠ t in atTop,leanOn (q t))
    {r d : ℝ} (e : ∀ i,u i ⬝ᵥ y=r) (f : ∀ i,u i ⬝ᵥ z=d) (σ : Label → ι) (x : V ℝ) :
    tri (cut σ (angle u x)) (cut σ (angle b y)) (cut σ (angle b z))=0 ∧
    tri (cut σ (angle (force m u) x)) (cut σ (angle b y)) (cut σ (angle b z))=0 := by
  have w : tri (ribbon (row (u ∘ σ) x) (row (force m u ∘ σ) x))
      (constV (row (b ∘ σ) y)) (constV (row (b ∘ σ) z))=0 := by
    refine ((cut_pos s σ x).det (cut_normal s l e σ) (cut_normal s l f σ)).zero ?_
    filter_upwards [h] with t a
    rw [show atScale q t ∘ σ=t⁻¹ • (q t ∘ σ) by rfl,row_scale_left,tri_mul₁,
      (a.slice σ).vanish,mul_zero]
  rw [ribbon,tri_sub₁,tri_mul₁,const_tri,const_tri] at w
  simp only [←slice]
  exact ⟨(strip w).1, PowerSeries.C_injective ((strip w).2.trans (map_zero _).symm)⟩

lemma for_each (s : Separate m I q v u) (l : Gives m q u b)
    (h : ∀ᶠ t in atTop,leanOn (q t)) (a : Aligned m u k)
    {d r : ℝ} (e : ∀ i,u i ⬝ᵥ y=r) (f : ∀ i,u i ⬝ᵥ z=d) (σ : Label → ι) (x : V ℝ)
    {p : ℝ} (hp : p ∈ slopes k) :
    tri (cut σ (angle u x)) (cut σ (group m u k p (angle b y))) (cut σ (angle b z))+
    tri (cut σ (angle u x)) (cut σ (angle b y)) (cut σ (group m u k p (angle b z)))=0 := by
  have w := law s l h a e f σ x
  let Y := angle b y
  let Z := angle b z
  let X := angle u x
  rw [cycle,grouped,cycle (constV (cut σ X)),cycle (constV (cut σ Y)),grouped] at w
  rw [cycle,cycle (cut σ X),cycle (cut σ Y)]
  refine isolated (S:=slopes k) (f:=fun p =>
     tri (cut σ (group m u k p Y)) (cut σ Z) (cut σ X)+
     tri (cut σ (group m u k p Z)) (cut σ X) (cut σ Y)) ?_ hp
  simp only [map_add,mul_add,Finset.sum_add_distrib]
  exact w

end Beam
