module

public import EqualStep.Frame

@[expose] public section
noncomputable section
namespace EqualStep
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {f g h q v : ℝ → ℝ} {u w a c d b : ℝ} {n i k : ℕ} {s p r : ps}
variable {ν t : ℝ}

open Tilt Four Strait Beam
variable {m : Label→ℝ} {o i j : Label} {x y z : V ℝ}
  {q v : ℝ→Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {α β γ σ ρ δ c r t p : ℝ}

def shape (δ t : ℝ) : Label→ℝ := ![0,0,δ,t]

def Sector (δ t : ℝ) := δ=1 ∨ (δ=0 ∧ t=1)

structure Offset (Y : Label→ℝ) (c p δ t : ℝ) : Prop where
  nz : c≠0
  form : Sector δ t
  eqn : ∀ i, Y i = c*(p*idx i+shape δ t i)

lemma split_depth {Y : Label→ℝ} (h : Y 0=0) (d : bend Y) :
    ∃ c p δ t, Offset Y c p δ t := by
  by_cases e : Y 2-2*Y 1=0
  · have f : Y 3-3*Y 1≠0 := by
      intro r
      apply d
      use Y 1
      intro i
      fin_cases i <;> norm_num [idx] <;> linarith
    refine ⟨_,Y 1/(Y 3-3*Y 1),0,1,f,.inr ⟨rfl,rfl⟩,?_⟩
    have k : Y 3-Y 1*3≠0 := by rw [mul_comm (Y 1) 3]; exact f
    intro i
    fin_cases i <;> norm_num [idx,shape,h] <;> field_simp <;> linarith
  refine ⟨_,Y 1/(Y 2-2*Y 1),1,(Y 3-3*Y 1)/(Y 2-2*Y 1),e,.inl rfl,?_⟩
  have k : Y 2-Y 1*2≠0 := by rw [mul_comm (Y 1) 2]; exact e
  intro i
  fin_cases i <;> norm_num [idx,shape,h] <;> field_simp <;> linarith

lemma Tilted.basis (d : Tilted u b x y z σ α β γ) :
    ∃ c p δ t, Offset (axis b 0 y) c p δ t :=
  split_depth (by simp [axis]) d.depth

lemma Tilted.initial (d : Tilted u b x y z σ α β γ) (i : Label) :
    axis u 0 y i=0 ∧ axis u 0 z i=0 := by
  rw [axis,axis,d.step,smul_dotProduct,smul_dotProduct,
    d.orthogonal.ef,d.orthogonal.ez,smul_zero]
  exact ⟨rfl,rfl⟩

lemma Tilted.fore (d : Tilted u b x y z σ α β γ) (i : Label) :
    axis b 0 x i=α*(σ*idx i)+β*axis b 0 y i := by
  have e : ∀ (a : Row Label ℝ) (k : V ℝ), axis a 0 k 0=0 := by simp [axis]
  simpa only [e,sub_zero,d.coord] using d.shear i 0

end EqualStep
