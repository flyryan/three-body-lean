module

public import Strait.View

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

lemma sum_read {f : ι→ℝ→ℝ} {w : ι→ps} (h : ∀ i,Reads t (f i) (w i)) :
    Reads t (fun r => ∑ i,f i r) (∑ i,w i) := by
  suffices ∀ S : Finset ι,Reads t (fun r => ∑ i∈S,f i r) (∑ i∈S,w i) from this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using read_const t 0
  | @insert i S e ih => simpa only [sum_insert e] using (h i).add ih

def cube (q : ℝ→Row ι ℝ) (X : ι→ℝ) (i j : ι) (r : ℝ) :=
  |X j-X i|^3 * (len (q r j-q r i))⁻¹^3

def cubes (q : ℝ→Row ι ℝ) (X : ι→ℝ) (t : ℝ) :=
  fun i j => jet t (cube q X i j)

def sound (q : ℝ→Row ι ℝ) (X : ι→ℝ) (x : V ℝ) (i j : ι) (r : ℝ) :=
  (X j-X i)⁻¹*((q r j-q r i) ⬝ᵥ x)

variable (s₀ : Four.Physical m I q v) (h₀ : t∈I)
include s₀ h₀

lemma cube_read (X : ι→ℝ) (i j : ι) : Reads t (cube q X i j) (cubes q X t i j) := by
  refine ⟨?_,rfl⟩
  by_cases h : i=j
  · subst j
    rw [show cube q X i i = fun _=>0 by funext r; simp [cube]]
    exact Eventually.of_forall fun _ => contDiffAt_const
  apply (s₀.open_time.eventually_mem h₀).mono
  intro r hr
  have a := (s₀.smooth hr).1
  have b := sub_ne_zero.mpr (s₀.apart r hr j i (Ne.symm h))
  have c : ContDiffAt ℝ ∞ (fun s => len (q s j-q s i)) r :=
    (cont_len b).comp (f:=fun s => q s j-q s i) r (by fun_prop)
  exact contDiffAt_const.mul ((c.inv (len_pos b).ne').pow 3)

lemma sound_read (X : ι→ℝ) (o : ι) (x : V ℝ) (i j : ι) :
    Reads t (sound q X x i j) (edge X (column q v t o x) i j) := by
  have a := (read_const t (X j-X i)⁻¹).mul
    ((view_read s₀ h₀ o x j).sub (view_read s₀ h₀ o x i))
  simp only [view_diff] at a
  exact a

lemma force_read (o i : ι) (x : V ℝ) (w : Function.Injective X) :
    Reads t (fun s => force m (q s) i ⬝ᵥ x)
      (push m X (cubes q X t) (column q v t o x) i) := by
  have a := sum_read (fun j => (read_const t (pull m X i j)).mul
    ((sound_read s₀ h₀ X o x i j).mul (cube_read s₀ h₀ X i j)))
  have d : (fun s => force m (q s) i ⬝ᵥ x) = fun s =>
      ∑ j,pull m X i j * (sound q X x i j s * cube q X i j s) := by
    funext r
    rw [force,sum_dotProduct]
    apply sum_congr rfl
    intro j _
    by_cases h : i=j
    · simp [h,pull]
    have b := sub_ne_zero.mpr (w.ne (Ne.symm h))
    have c := abs_ne_zero.mpr b
    simp only [smul_dotProduct,smul_eq_mul,pull,sound,cube]
    field_simp
  rw [d]
  exact a

lemma actual_lift (o : ι) (x : V ℝ) (w : Function.Injective X) :
    Lifted m X (cubes q X t) (column q v t o x) := by
  intro i
  rw [column_d2 s₀ h₀]
  exact (force_read s₀ h₀ o i x w).series

end Strait
