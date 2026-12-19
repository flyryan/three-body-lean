module

public import Oar.Skew

@[expose] public section
noncomputable section
namespace Oar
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
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a c : ℝ} {k : ℝ}

open Sail

open Ridge
variable {g : Profile} {o : ι}

/-- Reciprocity would send every affine dependence of velocities to a
dependence of the accelerations, by orthogonality to all their summands. -/
lemma reciprocal (flat : ∀ σ : Label → ι,Flat (u ∘ σ)) (w : breakUp m u) : Skew m u := by
  by_contra r
  unfold Skew at r
  push Not at r
  obtain ⟨σ,x,y,n⟩ := w
  let a := force m u
  let d := row (u ∘ σ) x ⨯₃ row (u ∘ σ) y
  let h : V ℝ := ∑ i : Idx,d i • (a (σ i.succ)-a (σ 0))
  have t (z : V ℝ) :
      h ⬝ᵥ z=tri (row (a ∘ σ) z) (row (u ∘ σ) x) (row (u ∘ σ) y) := by
    change _ = row (a ∘ σ) z ⬝ᵥ d
    rw [dotProduct_comm _ d]
    simp only [h,sum_dotProduct,smul_dotProduct,smul_eq_mul]
    rfl
  have b (i j : ι) : h ⬝ᵥ (u i-u j)=0 := by
    have f : row (a ∘ σ) (u i-u j)=row (u ∘ σ) (a i-a j) := by
      ext k
      rw [row_entry,row_entry,dotProduct_comm]
      exact r i j _ _
    rw [t,f,(flat σ).vanish]
  have c (i : ι) : a i ⬝ᵥ h=0 := by
    rw [dotProduct_comm]
    simp only [a,force,dotProduct_sum,dotProduct_smul,b,smul_zero,sum_const_zero]
  have zero : h=0 := by
    apply dotProduct_self_eq_zero.mp
    simp only [h,sum_dotProduct,smul_dotProduct,sub_dotProduct]
    exact sum_eq_zero fun i _=>by change d i • (a (σ i.succ) ⬝ᵥ h-a (σ 0) ⬝ᵥ h)=0
                                  rw [c,c,sub_zero,smul_zero]
  apply n
  rw [←slice,←slice,←slice,←cycle,←t,zero,zero_dotProduct]

end Oar
