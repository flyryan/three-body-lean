module

public import Strait.Intercept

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

omit [Fintype ι] in
lemma axis_at (o : ι) (u : Row ι ℝ) (x : V ℝ) : axis u o x o=0 := by
  simp [axis]

omit [Fintype ι] in
lemma normal_frame (x z : V ℝ) (a : x ⬝ᵥ x=1) (b : z ⬝ᵥ z=1)
    (c : x ⬝ᵥ z=0) : Ortho x (z ⨯₃ x) z := by
  refine ⟨a,?_,b,?_,(dotProduct_comm _ _).trans c,?_,rfl⟩
  · rw [cross_dot_cross,a,b,c,mul_zero,mul_one,sub_zero]
  · rw [dotProduct_comm,dot_normal']
  rw [dotProduct_comm,dot_normal]

omit [Fintype ι] in
lemma recover (e : area o a c X Y ≠ 0)
    (f : ∀ σ : Label→ι,tri (Beam.cut σ Z) (Beam.cut σ X) (Beam.cut σ Y)=0) :
    ∃ α β, Comb X Y Z α β := by
  have h := (fit e _).mpr (fun i=> f (pick o a c i))
  exact (own e).1.join (own e).2 h e

variable (s₀ : Four.Physical m I q v) (h₀ : t∈I)
include s₀ h₀

lemma transverse (p : ¬Plane I q) (l : Line x (q t)) (h : Ortho x y z) (o : ι) :
    ∃ a c,area o a c (axis (v t) o y) (axis (v t) o z)≠0 := by
  apply find_pivot
  intro u w f
  let n := u • y+w • z
  have zero : n=0 := by
    by_contra e
    apply p
    apply s₀.plane h₀ (i:=o) e
    · intro i
      rw [dotProduct_comm,l,smul_dotProduct]
      simp only [n,dotProduct_add,dotProduct_smul,h.ef,h.ez,smul_zero,zero_add]
    intro i
    have g := f i
    rw [axis_at,axis_at,sub_zero,sub_zero] at g
    rw [dotProduct_comm]
    simpa only [axis,n,dotProduct_add,dotProduct_smul,smul_eq_mul] using (show u*axis (v t) o y i+w*axis (v t) o z i=0 from g)
  have a := congrArg (fun v=> v ⬝ᵥ y) zero
  have b := congrArg (fun v=> v ⬝ᵥ z) zero
  simp only [n,add_dotProduct,smul_dotProduct,h.fn,h.nf,h.nn,h.fz,mul_zero,
    smul_eq_mul,mul_one,add_zero,zero_add,zero_dotProduct] at a b
  exact ⟨a,b⟩

end Strait
