module

public import LineBridge.Weights

@[expose] public section
noncomputable section
namespace LineBridge
open scoped Matrix Classical

open Four LinePencil LineSign
open LineSign.Pencil (atPoint)
variable {U V : ℝ}

open Tilt Horizon Beam Strait Firth Set Filter Topology
variable {m : Label→ℝ} {Q V₀ : ℝ→Four.Row Label ℝ} {u b : Four.Row Label ℝ}
  {I : Set ℝ} {o : Label} {x y z : Tilt.V ℝ} {α β γ μ ν : ℝ} {σ : Equiv.Perm Label}
  {D η δ p t ρ ζ : ℝ}
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))

lemma move (v : Row Label ℝ) (z : Tilt.V ℝ) (j : Label) :
    axis v (σ 0) z (σ j)=(axis v o z ∘ σ) j-(axis v o z ∘ σ) 0 :=
  (axis_diff v o z _ _).symm

variable (e : Alignment u b o x y z α β γ)
  (d : Units (m ∘ σ) (axis u o x ∘ σ) (axis b o y ∘ σ) U V D t ν η δ)

include d in
lemma origin_x (i : Label) : axis u (σ 0) x (σ i)=D*X U V i := by
  rw [move (o:=o),d.sites]

include d e

omit d in
lemma origin_y (i : Label) : axis u (σ 0) y (σ i)=0 ∧ axis u (σ 0) z (σ i)=0 := by
  simp only [axis,e.line (σ i) (σ 0),smul_dotProduct,e.orthogonal.ef,e.orthogonal.ez,smul_zero]
  exact ⟨trivial,trivial⟩

omit e in
lemma origin_by (i : Label) : axis b (σ 0) y (σ i)=D*(t*X U V i+δ*T U V i) := by
  rw [move (o:=o),d.rates]

lemma origin_bx (i : Label) : axis b (σ 0) x (σ i)=
    α*(D*X U V i)+β*(D*(t*X U V i+δ*T U V i)) := by
  rw [move (o:=o),show (axis b o x ∘ σ) i-(axis b o x ∘ σ) 0=
    α*((axis u o x ∘ σ) i-(axis u o x ∘ σ) 0)+
    β*((axis b o y ∘ σ) i-(axis b o y ∘ σ) 0) from e.shear _ _,d.sites,d.rates]

lemma origin_bz (i : Label) : axis b (σ 0) z (σ i)=γ*(D*X U V i) := by
  rw [move (o:=o),←d.sites]
  simp only [Function.comp_apply,e.along,Pi.smul_apply,smul_eq_mul,mul_sub]

lemma gap_length (i j : Label) :
    len (u (σ j)-u (σ i))= |D| * |X U V j-X U V i| := by
  have f : Beam.angle u x (σ j)-Beam.angle u x (σ i)=D*(X U V j-X U V i):=by
    rw [mul_sub,←origin_x d,←origin_x d,axis_diff,Beam.angle,Beam.angle,sub_dotProduct]
  rw [e.line _ _,f,len,smul_dotProduct,dotProduct_smul,e.orthogonal.en,smul_eq_mul,
    smul_eq_mul,mul_one,←sq,root_real,Real.sqrt_sq_eq_abs,abs_mul]

end LineBridge
