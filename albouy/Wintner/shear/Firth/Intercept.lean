module

public import Firth.Rule

@[expose] public section
noncomputable section
namespace Firth
open Set Filter Topology Polynomial
open Four Tilt Horizon Beam Finset Strait
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {ι : Type} {m X Y Z V₀ : ι→ℝ} {i j o a c : ι} {L : Grid ι}
  {u b : Row ι ℝ} {x y z : V ℝ} {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
  {N k ℓ : ℕ} {α β γ r s t : ℝ} {F H K : ι→ι→ℝ} {P B D : ι→ps} {J : ι→ι→ps}
variable {f g d w : ps} {E A : ι→ι→ps}
variable {b₁ b₂ b₃ : ℕ→ℝ}
variable [Fintype ι]
open scoped ContDiff
variable {f₁ f₂ : ℝ→ℝ}

variable {U W : ℝ → ps} {f₃ : ℝ → ℝ} {n : ℕ}
variable {pp bb dd : ℝ → ι → ps} {jj : ℝ → ι → ι → ps}
variable {μ : ℝ}

omit [Fintype ι] in
lemma constant_flat (h : tri (Beam.cut σ P) (Beam.cut σ B) (Beam.cut σ D)=0) :
    tri (Beam.cut σ (row P 0)) (Beam.cut σ (row B 0)) (Beam.cut σ (row D 0))=0 := by
  have h₀ := congrArg PowerSeries.constantCoeff h
  simpa only [Strait.row,PowerSeries.coeff_zero_eq_constantCoeff,Beam.cut,tri,
    Matrix.vec3_dotProduct,cross_apply,Matrix.cons_val,map_add,map_sub,map_mul,map_zero] using h₀

omit [Fintype ι] in
lemma first_flat (h : ∀ σ,tri (Beam.cut σ P) (Beam.cut σ B) (Beam.cut σ D)=0)
    (p : Plot X Y L) (hγ : 0<γ)
    (a : row P 0=X) (b : row B 0=Y) (d : row D 0=γ • X)
    (r : L.Holds (row D 1)) : L.Holds (row P 1) := by
  intro i
  have hd : ∀ k<1,atₚ k (off L D i)=0 := by
    intro k e
    rw [show k=0 by omega,off_read,d]
    apply p.xGood.both p.yGood (p:=γ) (r:=0) _ i
    intro i j; simp [mul_sub]
  have hp : ∀ k<1,atₚ k (off L P i)=0 := by
    intro k e
    rw [show k=0 by omega,off_read,a,p.xGood]
  have hb : ∀ k<1,atₚ k (off L B i)=0 := by
    intro k e
    rw [show k=0 by omega,off_read,b,p.yGood]
  have e := h (pick L.o L.a L.c i)
  rw [triplet] at e
  have w := congrArg (atₚ 1) e
  have z : atₚ 0 (slab L D P) = 0 := by
    rw [slab_read,d,a]
    simp only [area,Pi.smul_apply,smul_eq_mul]
    ring
  have t : area L.o L.a L.c (γ • X) Y = γ*area L.o L.a L.c X Y := by
    simp only [area,Pi.smul_apply,smul_eq_mul]
    ring
  rw [map_add,map_sub,map_zero,hold_mul _ _ hd,hold_mul _ _ hp,
    hold_mul _ _ hb,z,zero_mul,add_zero,slab_read L D B,
    off_read,off_read,b,d,t,r i,mul_zero,zero_sub,neg_eq_zero] at w
  exact (mul_eq_zero.mp w).resolve_left (mul_ne_zero hγ.ne' p.free)

variable (h : Separate m I q v u) (l : Gives m q u b) (np : ¬Plane I q)
    (flat : ∀ᶠ t in atTop,leanOn (q t))
include h l np
lemma section_area (a : Line x u) (g : Ortho x y z) (o : ι) :
    ∃ i j, area o i j (axis b o y) (axis b o z)≠0 := by
  obtain ⟨i,j,e⟩ := cross_section h l np a g o
  exact ⟨i,j,by simpa only [area,axis_diff,Beam.angle,sub_dotProduct] using e⟩

include flat
lemma site (a : Line x u) (g : Ortho x y z) (o : ι) :
    ∃ (z' : V ℝ) (γ : ℝ), x ⬝ᵥ z'=0 ∧ z' ⬝ᵥ z'=1 ∧ 0<γ ∧ axis b o z'=γ • axis u o x := by
  obtain ⟨i,j,w⟩ := section_area h l np a g o
  obtain ⟨pp,p⟩ := images h o x
  obtain ⟨bb,c⟩ := transverse_images h l (a.project g.ef o) o
  obtain ⟨dd,d⟩ := transverse_images h l (a.project g.ez o) o
  have t (σ : Label→ι) := constant_flat (actual_flat flat p c d 0 σ)
  simp only [p.origin (fun i=>limit_axis h.limit o i x),
    c.origin (normal_lim l o (a.project g.ef o)),
    d.origin (normal_lim l o (a.project g.ez o))] at t
  obtain ⟨u₁,w',e⟩ := recover w t
  let n := u₁ • y+w' • z
  have nz : x ⬝ᵥ n=0 := by
    simp only [n,dotProduct_add,dotProduct_smul,g.ef,g.ez,smul_zero,zero_add]
  have r (k : ι) : (b k-b o) ⬝ᵥ n = axis u o x k := by
    have v := e k o
    simp only [axis_at,sub_zero] at v
    simpa only [axis,n,dotProduct_add,dotProduct_smul,smul_eq_mul] using v.symm
  have e₀ : n≠0 := by
    intro c
    have t := r i
    rw [c,dotProduct_zero] at t
    apply area_ne_left w
    exact axial_axis a h.away o (t.symm.trans (axis_at _ _ _).symm)
  refine ⟨(len n)⁻¹ • n,(len n)⁻¹,by rw [dotProduct_smul,nz,smul_zero],normalized e₀,
    inv_pos.mpr (len_pos e₀),?_⟩
  funext k
  exact (dotProduct_smul _ _ _).trans (congrArg (fun z => (len n)⁻¹ • z) (r k))

end Firth
