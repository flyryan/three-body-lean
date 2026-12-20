module

public import Firth.Columns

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

lemma first_term (a : Echo f₁ U) (l : Tendsto (fun t => t*f₁ t - t*r + s*Real.log t)
    atTop (𝓝 α)) (z : ℝ) : atₚ 1 (U z)=α-s*z := by
  let p : Deck := fun i => if i=0 then C r else C α - C s * Polynomial.X
  have d : Fits f₁ p 1 := by
    constructor
    · intro k hk
      interval_cases k
      · simp [p]
      simp only [p,one_ne_zero,ite_false]
      exact (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_mul_le).trans (by simp)))
    have b := l.sub_const α
    rw [sub_self] at b
    refine b.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simp only [Horizon.cut,Finset.sum_range_succ,sum_range_zero,p,
      one_ne_zero,ite_false,ite_true,eval_sub,eval_C,eval_mul,eval_X,pow_zero,pow_one]
    field_simp
    ring
  obtain ⟨q,h,k⟩ := a 1
  rw [←k 1 le_rfl,h.unique d 1 le_rfl]
  simp [p]

lemma leading (l : Gives m q u b) (p : Image (atScale q) o x pp) (z : ℝ) :
    row (pp z) 1 = fun i => axis b o x i - axis (force m u) o x i*z := by
  funext i
  apply first_term (r:=axis u o x i) (p i)
  refine (limit_axis l.tend o i x).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [axis_shift]
  simp only [axis,corrected,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    sub_dotProduct,add_dotProduct,smul_dotProduct,smul_eq_mul]
  field_simp
  ring

lemma normal_lim (l : Gives m q u b) (o : ι) (a : ∀ i,u i ⬝ᵥ z = r) (i : ι) :
    Tendsto (fun t => axis (q t) o z i) atTop (𝓝 (axis b o z i)) := by
  simpa [height,axis,sub_dotProduct] using (l.normal_limit a i).sub (l.normal_limit a o)

lemma Echo.pow (h : Echo f₁ U) (n : ℕ) : Echo (fun t => f₁ t^n) (fun z => U z^n) := by
  induction n with
  | zero => simpa using echo_const 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

omit [Fintype ι] in
lemma sound_echo (p : Image q o x pp) (X : ι→ℝ) (i j : ι) :
    Echo (sound q X x i j) (fun z => edge X (pp z) i j) := by
  unfold sound
  simpa only [axis_diff,edge] using
    (echo_const (X j-X i)⁻¹).mul ((p j).sub (p i))

lemma acceleration (m : ι→ℝ) (p : Image (atScale q) o x pp)
    (k : Weights q X jj) (w : Function.Injective X) (i : ι) :
    Echo (fun s => force m (atScale q s) i ⬝ᵥ x)
      (fun z => Strait.push m X (jj z) (pp z) i) := by
  have a := echo_sum Finset.univ (fun j _ => (echo_const (pull m X i j)).mul
    ((sound_echo p X i j).mul (k i j)))
  apply a.congr
  filter_upwards with t
  rw [force,sum_dotProduct]
  apply sum_congr rfl
  intro j _
  by_cases h : i=j
  · simp [h,pull]
  have b := sub_ne_zero.mpr (w.ne (Ne.symm h))
  have c := abs_ne_zero.mpr b
  simp only [smul_dotProduct,smul_eq_mul,pull,sound,cube]
  field_simp

end Firth
