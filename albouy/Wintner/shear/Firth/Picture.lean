module

public import Firth.Intercept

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
variable [Fintype ι]
open scoped ContDiff
variable {f₁ f₂ : ℝ→ℝ}

variable {U W : ℝ → ps} {f₃ : ℝ → ℝ} {n : ℕ}
variable {pp bb dd : ℝ → ι → ps} {jj : ℝ → ι → ι → ps}
variable {μ : ℝ}

structure Picture (m : ι→ℝ) (q : ℝ→Row ι ℝ) (u b : Row ι ℝ)
    (o : ι) (x y z : V ℝ) (μ γ : ℝ) (pp bb dd : ℝ→ι→ps) : Prop where
  along : Image (atScale q) o x pp
  across : Image q o y bb
  far : Image q o z dd
  p₀ : ∀ s,row (pp s) 0=axis u o x
  p₁ : ∀ s,row (pp s) 1=fun i=>axis b o x i - μ*axis u o x i*s
  b₀ : ∀ s,row (bb s) 0=axis b o y
  d₀ : ∀ s,row (dd s) 0=γ • axis u o x
  d₁ : ∀ s,row (dd s) 1=(γ*μ/2) • axis u o x
  flat : ∀ s σ,tri (Beam.cut σ (pp s)) (Beam.cut σ (bb s)) (Beam.cut σ (dd s))=0
  zero : ∀ i, moment m (axis u o x) (axis b o y) 0 i=force m u i ⬝ᵥ x

lemma along_moment (m : ι→ℝ) (o : ι) (Y : ι→ℝ) (a : Line x u) (e : x ⬝ᵥ x=1) (i : ι) :
    moment m (axis u o x) Y 0 i = force m u i ⬝ᵥ x := by
  have h (i j : ι) : len (u j-u i)=|axis u o x j-axis u o x i| := by
    rw [axis_diff,sub_dotProduct,a j i,scaled_len,
      show len x=1 by rw [len,root_real,e,Real.sqrt_one],mul_one]
    rfl
  simp only [Strait.moment,Strait.mean,force,sum_dotProduct,smul_dotProduct,smul_eq_mul,
    h,←axis_diff u o x,Strait.pull,pow_zero,mul_one]

variable (h : Separate m I q v u) (l : Gives m q u b)
  (flat : ∀ᶠ t in atTop,leanOn (q t)) (e : CenteredLine m u μ)
include h l flat e

lemma picture (a : Line x u) (g : Ortho x y z) (d : axis b o z=γ • axis u o x) :
    ∃ pp bb dd, Picture m q u b o x y z μ γ pp bb dd := by
  obtain ⟨pp,p⟩ := images h o x
  obtain ⟨bb,c⟩ := transverse_images h l (a.project g.ef o) o
  obtain ⟨dd,y₀⟩ := transverse_images h l (a.project g.ez o) o
  exact ⟨pp,bb,dd,p,c,y₀,p.origin (fun i=>limit_axis h.limit o i x),e.first l p,
    c.origin (normal_lim l o (a.project g.ef o)),
    fun s=>(y₀.origin (normal_lim l o (a.project g.ez o)) s).trans d,
    transverse_law h l e (a.project g.ez o) d y₀,actual_flat flat p c y₀,along_moment m o _ a g.en⟩

lemma normalize (np : ¬Plane I q) (o : ι) (r : Straight u) : ∃ β, Slope u b β := by
  obtain ⟨x,y,z,a,g⟩ := r.choose
  obtain ⟨n,γ,d,b₀,hg,k⟩ := site h l np flat a g o
  have w := normal_frame x n g.en b₀ d
  obtain ⟨i,j,u₀⟩ := section_area h l np a w o
  have t := cross_area u₀ k
  have f : Plot (axis u o x) _ (frame t) :=
    ⟨axial_axis a h.away o,(own t).1,(own t).2,t⟩
  obtain ⟨pp,bb,dd,v₀⟩ := picture h l flat e a w k
  have c := first_flat (v₀.flat 0) f hg (v₀.p₀ 0) (v₀.b₀ 0) (v₀.d₀ 0)
    (by
      rw [v₀.d₁]
      apply f.xGood.both f.yGood (p:=γ*μ/2) (r:=0)
      intro i j;simp [mul_sub])
  simp only [v₀.p₁,mul_zero,sub_zero] at c
  obtain ⟨α,β,t⟩ := f.xGood.join f.yGood c f.free
  exact ⟨β,o,x,_,n,α,γ,a,w,hg,k,t⟩

end Firth
