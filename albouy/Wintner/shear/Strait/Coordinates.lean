module

public import Strait.Transverse

@[expose] public section
noncomputable section
namespace Strait
open Set Filter Topology Polynomial
open Four Tilt Horizon Beam Finset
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

/-- Relative position and velocity columns at the instant in question.
    The line coordinate is X and the transverse velocity coordinate is Y. -/
structure Alignment (u b : Row ι ℝ) (o : ι) (x y z : V ℝ) (α β γ : ℝ) : Prop where
  line : Line x u
  orthogonal : Ortho x y z
  positive : 0 < γ
  along : axis b o z=γ • axis u o x
  shear : Comb (axis u o x) (axis b o y) (axis b o x) α β

def Slope (u b : Row ι ℝ) (β : ℝ) := ∃ o x y z α γ, Alignment u b o x y z α β γ

omit [Fintype ι] in
lemma cross_area (e : area o a c Y Z ≠ 0) (s : Z=γ • X) :
    area o a c X Y≠0 := by
  intro w
  apply e
  rw [s]
  simp only [area,Pi.smul_apply,smul_eq_mul] at *
  linear_combination -γ*w

omit [Fintype ι] in
lemma invert (d : Z=γ • X) (h : Comb Y Z V₀ α β) :
    Comb X Y V₀ (β*γ) α := by
  intro i j
  rw [h i j,d]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

variable (s₀ : Four.Physical m I q v) (h₀ : t∈I)
include s₀ h₀

lemma pick_axis (p : ¬Plane I q) (f : ∀ᶠ r in 𝓝 t,leanOn (q r))
    (l : Line x (q t)) (a : Ortho x y z) (o : ι) :
    ∃ (z' : V ℝ) (γ : ℝ), x ⬝ᵥ z'=0 ∧ z' ⬝ᵥ z'=1 ∧ 0<γ ∧ axis (v t) o z'=γ • axis (q t) o x := by
  obtain ⟨i,j,w⟩ := transverse s₀ h₀ p l a o
  obtain ⟨u,w',e⟩ := recover w (fun σ=>(conditions s₀ h₀ l o a.ef a.ez f σ).1)
  let n := u • y+w' • z
  have d : x ⬝ᵥ n=0 := by
    simp only [n,dotProduct_add,dotProduct_smul,a.ef,a.ez,smul_zero,zero_add]
  have r (k : ι) : (v t k-v t o) ⬝ᵥ n = axis (q t) o x k := by
    have g := e k o
    simp only [axis_at,sub_zero] at g
    simpa only [axis,n,dotProduct_add,dotProduct_smul,smul_eq_mul] using g.symm
  have h : n≠0 := by
    intro b
    have z₀ := r i
    rw [b,dotProduct_zero] at z₀
    apply area_ne_left w
    exact axial_axis l (s₀.apart t h₀) o (z₀.symm.trans (axis_at _ _ _).symm)
  refine ⟨(len n)⁻¹ • n,(len n)⁻¹,by rw [dotProduct_smul,d,smul_zero],normalized h,
    inv_pos.mpr (len_pos h),?_⟩
  funext k
  exact (dotProduct_smul _ _ _).trans (congrArg (fun z => (len n)⁻¹ • z) (r k))

lemma normalize (p : ¬Plane I q) (f : ∀ᶠ r in 𝓝 t,leanOn (q r)) (o : ι)
    (a : Straight (q t)) : ∃ β, Slope (q t) (v t) β := by
  obtain ⟨x,y,z,l,h⟩ := a.choose
  obtain ⟨n,γ,d,b,e,k⟩ := pick_axis s₀ h₀ p f l h o
  have g := normal_frame x n h.en b d
  obtain ⟨i,j,w⟩ := transverse s₀ h₀ p l g o
  obtain ⟨α,β,v⟩ := recover w (fun σ => (conditions s₀ h₀ l o g.ef g.ez f σ).2)
  exact ⟨α,o,x,_,n,β*γ,γ,l,g,e,k,invert k v⟩

end Strait
