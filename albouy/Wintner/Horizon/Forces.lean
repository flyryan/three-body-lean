module

public import Horizon.Known
public import Four.Physical

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {I : Set ℝ}
  {q v : ℝ → Row ι ℝ} {u : Row ι ℝ}

def atScale (q : ℝ → Row ι ℝ) (t : ℝ) := t⁻¹ • q t

omit [Fintype ι] in
lemma scaled (q : ℝ → Row ι ℝ) (i : ι) (j : Idx) (t : ℝ) :
    atScale q t i j=q t i j/t := by
  rw [div_eq_inv_mul]
  rfl

lemma norm_scale (x : V ℝ) {t : ℝ} (s : 0<t) : len (t • x)=t*len x := by
  rw [len,len,root_real,root_real,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ←mul_assoc,Real.sqrt_mul (mul_self_nonneg _),Real.sqrt_mul_self s.le]

lemma force_scale (q : ℝ → Row ι ℝ) (m : ι → ℝ) (i : ι) (k : Idx) {t : ℝ} (s : 0<t) :
    force m (atScale q t) i k/t/t=force m (q t) i k := by
  simp only [force,Finset.sum_apply,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : atScale q t j-atScale q t i=t⁻¹ • (q t j-q t i) := (smul_sub t⁻¹ (q t j) (q t i)).symm
  rw [e,norm_scale _ (inv_pos.mpr s)]
  simp only [Pi.smul_apply,smul_eq_mul,mul_inv_rev,inv_inv]
  field_simp

lemma known_dot {X Y : ℝ → V ℝ} {x y : V ℝ} {n : ℕ}
    (h : ∀ i, Known n (fun t => X t i) (x i))
    (k : ∀ i, Known n (fun t => Y t i) (y i)) :
    Known n (fun t => X t ⬝ᵥ Y t) (x ⬝ᵥ y) :=
  known_sum _ (u:=fun i t => X t i*Y t i) (v:=fun i => x i*y i) (fun i _ => (h i).mul (k i))

lemma known_len {X : ℝ → V ℝ} {x : V ℝ} {n : ℕ}
    (h : ∀ i, Known n (fun t => X t i) (x i)) (hx : x≠0) :
    Known n (fun t => len (X t)) (len x) := by
  simp only [len,root_real]
  exact (known_dot h h).root (dot_pos hx)

omit [Fintype ι] in
lemma known_term {n : ℕ} (m : ι → ℝ)
    (h : ∀ i k, Known n (fun t => q t i k) (u i k)) (p : Apart u) (i j : ι) :
    Known n (fun t => m j*(len (q t j - q t i))⁻¹ ^ 3) (m j*(len (u j-u i))⁻¹ ^ 3) := by
  by_cases e : j=i
  · subst j
    simpa only [sub_self] using known_const n (m i*(len (0 : V ℝ))⁻¹ ^3)
  have w := sub_ne_zero.mpr (p j i e)
  have y := known_len (X:=fun t => q t j-q t i) (fun r => (h j r).sub (h i r)) w
  exact (known_const n _).mul ((y.inv (len_pos w).ne').pow _)

lemma known_force {n : ℕ} (m : ι → ℝ)
    (h : ∀ i k, Known n (fun t => q t i k) (u i k)) (p : Apart u) (i : ι) (k : Idx) :
    Known n (fun t => force m (q t) i k) (force m u i k) := by
  simp only [force,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  exact known_sum _ (u:=fun j t => m j*(len (q t j-q t i))⁻¹^3 * (q t j k-q t i k))
    (v:=fun j => m j*(len (u j-u i))⁻¹^3*(u j k-u i k))
    (fun j _ => (known_term m h p i j).mul ((h j k).sub (h i k)))

end Horizon
