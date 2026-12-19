module

public import Sail.Pivot
public import Sail.Intercept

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

lemma leading (s : Separate m I q v u) (l : Gives m q u b)
    (h : ∀ᶠ t in atTop,leanOn (q t)) (e : ∀ i j,(u i-u j) ⬝ᵥ z=0)
    (σ : Label → ι) (x y : V ℝ) :
    tri (ribbon (row (u ∘ σ) x) (row (force m u ∘ σ) x))
      (ribbon (row (u ∘ σ) y) (row (force m u ∘ σ) y))
      (constV (row (b ∘ σ) z))=0 := by
  have v : ∀ i,u i ⬝ᵥ z=u (σ 0) ⬝ᵥ z := fun i =>
    sub_eq_zero.mp ((sub_dotProduct _ _ _).symm.trans (e i (σ 0)))
  apply ((cut_pos s σ x).det (cut_pos s σ y) (cut_normal s l v σ)).zero
  filter_upwards [h] with t k
  have d := (k.slice σ).vanish x y z
  have w (r : V ℝ) : row (atScale q t ∘ σ) r=t⁻¹ • row (q t ∘ σ) r :=
    row_scale_left (q t ∘ σ) r t⁻¹
  rw [w,w,tri_mul₁,tri_mul₂,d,mul_zero,mul_zero]

lemma read_offset (s : Separate m I q v u) (l : Gives m q u b)
    (h : ∀ᶠ t in atTop,leanOn (q t)) (o : ι)
    (v : ¬Straight u) (w : z≠0) (e : ∀ i j,(u i-u j) ⬝ᵥ z=0) :
    ∃ y : V ℝ, aligned u b y z ∧ z ⬝ᵥ y=0 := by
  let n := Tilt.unit z
  obtain ⟨r,d,q'⟩ := Tilt.normal_one z
  let y := Tilt.unit r
  let x := n ⨯₃ y
  have t : n ⬝ᵥ y=0 := by
    simp only [n,y,Tilt.unit,smul_dotProduct,dotProduct_smul,q',smul_zero]
  have k := (len_pos w).ne'
  have c : coordinates x y z := by
    have r' := axes (unit_one w) (unit_one d) t k
    rwa [show len z • n=z by rw [show n=Tilt.unit z from rfl,Tilt.unit,smul_smul,
      mul_inv_cancel₀ k,one_smul]] at r'
  obtain ⟨i,j,a⟩ := pivot v c e o
  have g : (frame a).Holds (angle b z) := by
    rw [Beam.fit]
    intro l'
    have p := (ribbon_zero (leading s l h e (pick o i j l') x y)).1
    rw [slice,slice,slice,←cycle] at p
    exact p
  obtain ⟨α,β,A⟩ := (own a).1.join (own a).2 g a
  refine ⟨α • x+β • y,?_,?_⟩
  · intro j k
    rw [A]
    simp only [angle,dotProduct_add,dotProduct_smul,smul_eq_mul]
    ring
  have zh : z=len z • n := by
    rw [show n=Tilt.unit z from rfl,Tilt.unit,smul_smul,mul_inv_cancel₀ k,one_smul]
  calc
    _ = (len z • n) ⬝ᵥ (α • x+β • y) := congrArg (fun h=>h ⬝ᵥ _) zh
    _ = 0 := by simp [x,dotProduct_add,dotProduct_smul,smul_dotProduct,t,dot_self_cross]

end Sail
