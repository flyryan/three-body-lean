module

public import Ridge.Obstruction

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

def breakUp (m : ι→ℝ) (u : Row ι ℝ) : Prop :=
  ∃ (σ : Label→ι) (x y : V ℝ),tri (cut σ (angle u x)) (cut σ (angle u y))
    (cut σ (angle (force m u) x))≠0

omit [Fintype ι] in
lemma columns {W : Row ι ℝ} (axes : coordinates x y z) (g : ∀ i j,(W i-W j) ⬝ᵥ z=0)
    (n : V ℝ) (σ : Label→ι) :
    cut σ (angle W n)=(x ⬝ᵥ n) • cut σ (angle W x)+(y ⬝ᵥ n) • cut σ (angle W y) := by
  funext a
  have k := split_dot axes (g (σ a.succ) (σ 0)) (g:=n)
  simp only [sub_dotProduct] at k
  rw [dotProduct_comm n x,dotProduct_comm n y] at k
  simp only [Beam.cut,angle,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  linear_combination k

lemma loss_rank {X Y A B : V ℝ} (s t u v : ℝ)
    (r : tri (s • X+t • Y) (u • X+v • Y) (s • A+t • B)≠0) (k : tri B X Y=0) :
    tri X Y A≠0 := by
  intro h
  have e := (cycle B X Y).symm.trans k
  have a : tri Y X A=0 := by rw [anti1,h,neg_zero]
  have b : tri Y X B=0 := by rw [anti1,←cycle,k,neg_zero]
  apply r
  simp only [tri_add₁,tri_mul₁,tri_add₂,tri_mul₂,tri_add₃,tri_mul₃,
    diag1,h,e,a,b,mul_zero,add_zero]

lemma out_of_plane (axes : coordinates x y z) (n : ∀ i j,(u i-u j) ⬝ᵥ z=0)
    (t : breakUp m u)
    (e : ∀ σ : Label→ι,tri (cut σ (angle (force m u) y)) (cut σ (angle u x))
      (cut σ (angle u y))=0) :
    ∃ σ : Label → ι,tri (cut σ (angle u x)) (cut σ (angle u y))
      (cut σ (angle (force m u) x))≠0 := by
  have a (i : ι) : force m u i ⬝ᵥ z=0 := by
    simp only [force,sum_dotProduct,smul_dotProduct,n,smul_zero,sum_const_zero]
  have b (i j : ι) : (force m u i-force m u j) ⬝ᵥ z=0 :=
    by rw [sub_dotProduct,a,a,sub_self]
  obtain ⟨σ,i,j,f⟩ := t
  conv at f =>
    lhs
    arg 1; rw [columns axes n i]
  conv at f =>
    lhs
    arg 2; rw [columns axes n j]
  rw [columns axes b i] at f
  exact ⟨σ,loss_rank _ _ _ _ f (e σ)⟩

end Ridge
