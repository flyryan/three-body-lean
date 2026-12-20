module

public import Firth.Signs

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
open Chords

variable (p : Design m X Y a o c) (pos : ∀ i, 0<m i)
include p pos

theorem balance :
    ∃ t∈Ioo (0:ℝ) 1, Beam.drive m (Beam.cast X Y t) c - Beam.drive m (Beam.cast X Y t) o =
      t * (Beam.drive m (Beam.cast X Y t) a - Beam.drive m (Beam.cast X Y t) o) := by
  let F := fun t => flow m X Y c t-flow m X Y o t-t*(flow m X Y a t-flow m X Y o t)
  have h : ContinuousOn F (Icc (0:ℝ) 1) := ((spread p c).sub (spread p o)).sub
    (continuousOn_id.mul ((spread p a).sub (spread p o)))
  have u : F 0 < 0 := by
    unfold F;rw [zero_mul,sub_zero]
    exact sub_neg.mpr ((left_nonpos p pos).trans_lt (origin_nonneg p pos))
  have w : 0 < F 1 := by
    unfold F;rw [one_mul]
    linarith [right_pos p pos,end_nonpos p pos]
  obtain ⟨t,ht,b⟩ := intermediate_value_Ioo zero_le_one h (show 0 ∈ Ioo (F 0) (F 1) from ⟨u,w⟩)
  refine ⟨t,ht,?_⟩
  apply mul_left_cancel₀ (show t^2*(1-t)^2 ≠0 by
    have d:=ht.1;have e:=sub_pos.mpr ht.2;positivity)
  simp only [F,flow_eq m X Y _ ht] at b
  linear_combination b

omit pos in
lemma centered (t : ℝ)
    (k : Beam.drive m (Beam.cast X Y t) c - Beam.drive m (Beam.cast X Y t) o =
      t * (Beam.drive m (Beam.cast X Y t) a - Beam.drive m (Beam.cast X Y t) o)) :
    ∃ μ, CenteredLine m (speed (Beam.cast X Y t)) μ := by
  let R := Beam.cast X Y t
  have g := p.closed (launch_model p t)
  have r (i : ι) : Beam.drive m R i-Beam.drive m R o =
      R i*(Beam.drive m R a-Beam.drive m R o) := by
    have b := congrFun (g i) 2
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,speed_force,k] at b
    rw [b]
    simp only [R,Beam.cast]
    ring
  let n : V ℝ := ![0,0,1]
  have l : Line n (speed R) := by
    intro i j
    ext k
    fin_cases k <;> simp [n,Beam.angle,speed]
  refine ⟨Beam.drive m R a-Beam.drive m R o,fun i j=>?_⟩
  change force m (speed R) j-force m (speed R) i= _ • (speed R j - speed R i)
  rw [l.field m j i,l j i,smul_smul]
  congr 1
  simp only [Beam.angle,n,Matrix.vec3_dotProduct,Matrix.cons_val,mul_zero,zero_add,mul_one,
    speed_force]
  change Beam.drive m R j-Beam.drive m R i=_*(R j-R i)
  linear_combination r j-r i

theorem central_projection :
    ∃ t∈Ioo (0:ℝ) 1, Function.Injective (Beam.cast X Y t) ∧
      ∃ μ,CenteredLine m (speed (Beam.cast X Y t)) μ := by
  obtain ⟨t,h,k⟩ := balance p pos
  exact ⟨t,h,interior_line p h,centered p t k⟩

end Firth
