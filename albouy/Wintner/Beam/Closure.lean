module

public import Beam.Weights
public import Beam.Extract

@[expose] public section
noncomputable section
namespace Beam
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
variable {X Y Z : ι → ℝ} {a c o i : ι} {L : Grid ι}

variable [Fintype ι] {k : ι → ι → ℝ} {p r d : ℝ} {a₁ : ι}

lemma group_linear (l : Comb Y Z X p r) (m : ι → ℝ) (u : Row ι ℝ) (k : ι → ι → ℝ) (d : ℝ) :
    Comb (group m u k d Y) (group m u k d Z) (group m u k d X) p r := by
  have h (i : ι) :
      group m u k d X i=p*group m u k d Y i + r*group m u k d Z i := by
    rw [group,group,group,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split
    · simp only [interaction,l j i]
      ring
    ring
  intro i j
  rw [h i,h j]
  ring

lemma inherit_x (l : Comb Y Z X p r)
    (e : tri (cut σ X) (cut σ (group m u k d Y)) (cut σ Z)+
      tri (cut σ X) (cut σ Y) (cut σ (group m u k d Z))=0) :
    tri (cut σ (group m u k d X)) (cut σ Y) (cut σ Z)=0 := by
  rw [(group_linear l _ _ _ d).read]
  rw [l.read] at e
  simp only [tri_add₁,tri_mul₁,diag2,diag1,mul_zero,zero_add,add_zero] at e ⊢
  rw [anti1 (cut σ Y),cycle (cut σ Z),cycle (cut σ Y),anti _ (cut σ Z)] at e
  linear_combination -e

lemma group_x (s : Separate m I q v u) (l : Gives m q u b) (h : ∀ᶠ t in atTop,leanOn (q t))
    (a : Aligned m u k) {r p : ℝ} (e : ∀ i,u i ⬝ᵥ y=r) (f : ∀ i,u i ⬝ᵥ z=p)
    (w : area o a₁ c (angle b y) (angle b z)≠0) (x : V ℝ)
    {d : ℝ} (hd : d∈slopes k) : (frame w).Holds (group m u k d (angle u x)) := by
  have g := (fit w _).mpr (fun i => (origin s l h e f (pick o a₁ c i) x).1)
  obtain ⟨p,r,hx⟩ := (own w).1.join (own w).2 g w
  refine (fit w _).mpr (fun i => inherit_x hx ?_)
  exact for_each s l h a e f _ x hd

end Beam
