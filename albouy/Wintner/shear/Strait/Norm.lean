module

public import Strait.Field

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
lemma norm_identity (h : Ortho x y z) (w : V ℝ) :
    (w ⬝ᵥ x)*(w ⬝ᵥ x) + (w ⬝ᵥ y)*(w ⬝ᵥ y) + (w ⬝ᵥ z)*(w ⬝ᵥ z)=len w ^ 2 := by
  have j := congrArg (fun a => a ⬝ᵥ w) (h.resolve w)
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,dotProduct_comm x w,dotProduct_comm y w,
    dotProduct_comm z w] at j
  exact j.symm.trans (len_sq w).symm

lemma ratio (a r : ℝ) (b : a ≠ 0) (v : r ≠ 0) :
    (a⁻¹^2*r^2)^3 * (|a|^3*r⁻¹^3)^2=1 := by
  rw [mul_pow _ _ 2,←pow_mul,show 3*2=2*3 by norm_num,pow_mul,sq_abs]
  field_simp

variable (s₀ : Four.Physical m I q v) (h₀ : t∈I)
include s₀ h₀

lemma radial_norm (h : Ortho x y z) (w : Function.Injective X) {o : ι}
    (b : column q v t o y=bump B) (d : column q v t o z=bump D)
    (i j : ι) (hij : i≠j) :
    distSeries X (column q v t o x) B D i j ^ 3 * cubes q X t i j ^ 2=1 := by
  have a := sound_read s₀ h₀ X o x i j
  have u := sound_read s₀ h₀ X o y i j
  have e := sound_read s₀ h₀ X o z i j
  rw [b] at u
  rw [d] at e
  have k := (((((a.mul a).add (u.mul u)).add (e.mul e)).pow 3).mul
    ((cube_read s₀ h₀ X i j).pow 2))
  rw [← map_one pc]
  apply k.same (read_const t 1)
  apply (s₀.open_time.eventually_mem h₀).mono
  intro r hr
  have l := ratio (X j-X i) (len (q r j-q r i)) (sub_ne_zero.mpr (w.ne hij.symm))
    (len_pos (sub_ne_zero.mpr (s₀.apart r hr j i hij.symm))).ne'
  rw [← norm_identity h] at l
  simp only [sound,cube]
  convert l using 1
  ring

lemma first_cube (o : ι) (a : Line x (q t)) (b : x ⬝ᵥ x=1) (i j : ι) (hij : i≠j) :
    atₚ 0 (cubes q (axis (q t) o x) t i j)=1 := by
  rw [(cube_read s₀ h₀ _ i j).head,cube,axis_diff,sub_dotProduct,a j i,scaled_len,
    show len x=1 by rw [len,root_real,b,Real.sqrt_one],mul_one]
  have d := sub_ne_zero.mpr ((a.inject (s₀.apart _ h₀)).ne hij.symm)
  simp only [Beam.angle] at d ⊢
  field_simp

end Strait
