module

public import Crown.Centre

@[expose] public section
noncomputable section
namespace Crown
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

open Ridge
open scoped Classical
variable {a' j' : ι}
local notation "U" => angle u x
local notation "T" => tall m u y
local notation "Z'" => offset m u x k
local notation "list" => Hit (angle u x) (tall m u y) (offset m u x k)
variable (p : Oriented m u b x y z k)

structure Frame (m : ι→ℝ) (u b : Row ι ℝ) (x y z : V ℝ) (k : ℝ)
    : Prop extends Oriented m u b x y z k where
  norm : x ⬝ᵥ x=1
  xy : x ⬝ᵥ y=0
  xz : x ⬝ᵥ z=0
  nz : z≠0

theorem start (e : ∀ᶠ t in atTop,leanOn (q t)) (s : Separate m I q v u)
    (l : Gives m q u b) (np : ¬Plane I q) (w : breakUp m u) :
    ∃ x y z k, Frame m u b x y z k := by
  obtain ⟨σ,_⟩ := id w
  obtain ⟨z,a,n⟩ := normal_exists s e w
  obtain ⟨u₀,t,g⟩ := read_offset s l e (σ 0) w.not_line a n
  have c : u₀≠0 := by
    intro zero
    apply np (s.plane l (σ 0) _ a n ?_)
    intro i j
    simpa [angle,zero,sub_dotProduct] using t i j
  let y := Tilt.unit u₀
  let o := Tilt.unit z
  have j : (len u₀)⁻¹≠0 := (inv_pos.mpr (len_pos c)).ne'
  have orth : o ⬝ᵥ y=0 := by
    simp only [y,o,Tilt.unit,dotProduct_smul,smul_dotProduct,g,smul_zero]
  have f := axes (unit_one a) (unit_one c) orth (mul_ne_zero j (len_pos a).ne')
  have m' : ((len u₀)⁻¹*len z) • Tilt.unit z=(len u₀)⁻¹ • z := by
    rw [mul_smul,Tilt.unit,smul_smul (len z),mul_inv_cancel₀ (len_pos a).ne',one_smul]
  rw [m'] at f
  obtain ⟨d,L⟩ := locate s l e w f (fun i j=>by simp [dotProduct_smul,n])
    (fun i j=>by
      simp only [angle,Tilt.unit,dotProduct_smul,smul_eq_mul,←mul_sub]
      exact congrArg _ (t i j))
  refine ⟨_,_,_,d,L,?_,?_,?_,smul_ne_zero j a⟩
  · change (o ⨯₃ y) ⬝ᵥ (o ⨯₃ y)=1
    rw [cross_dot_cross,show o ⬝ᵥ o=1 from unit_one a,show y ⬝ᵥ y=1 from unit_one c,
      orth,mul_one,zero_mul,sub_zero]
  · rw [dotProduct_comm,dot_cross_self]
  · rw [←m',dotProduct_smul,dotProduct_comm,dot_self_cross,smul_zero]

end Crown
