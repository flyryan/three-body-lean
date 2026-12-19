module

public import Ridge.Columns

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

lemma breakUp.not_line (t : breakUp m u) : ¬Straight u := by
  intro s
  obtain ⟨e,_,_,c,_⟩ := s.choose
  obtain ⟨σ,x,y,h⟩ := t
  have f (z : V ℝ) : cut σ (angle u z)=(e ⬝ᵥ z) • cut σ (angle u e) := by
    funext i
    simp only [Beam.cut,angle,Pi.smul_apply,smul_eq_mul]
    rw [←sub_dotProduct,c,smul_dotProduct,smul_eq_mul,mul_comm]
    rfl
  apply h
  rw [f x,f y,tri_mul₁,tri_mul₂,diag1,mul_zero,mul_zero]

lemma locate (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) (t : breakUp m u)
    (h : coordinates x y z) (w : ∀ i j,(u i-u j) ⬝ᵥ z=0)
    (g : aligned u b y z) : ∃ k, Oriented m u b x y z k := by
  let A := angle (force m u) x
  let B := angle (force m u) y
  have z₀ (τ : Label → ι) :
      tri (cut τ B) (cut τ (angle u x)) (cut τ (angle u y))=0 ∧
      tri (cut τ B) (cut τ A) (cut τ (angle u y))=0 := by
    have j := leading s l e w τ x y
    rw [g.read] at j
    simp only [slice] at j
    obtain ⟨_,u,v⟩ := ribbon_zero j
    rw [diag3,zero_add] at u
    constructor
    · rw [anti1,neg_eq_zero];exact u
    rw [anti1,neg_eq_zero];exact v
  obtain ⟨σ,f⟩ := out_of_plane h w t (fun τ => (z₀ τ).1)
  obtain ⟨k,r⟩ := rank f (fun τ => (z₀ τ).1) (z₀ σ).2
  exact ⟨k,w,h,g,fun i j=>by rw [zero_mul,zero_add];exact r i j,σ,f⟩

end Ridge
