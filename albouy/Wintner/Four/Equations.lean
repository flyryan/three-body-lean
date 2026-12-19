module

public import Four.Degenerate

/-! The Newton system with a separate gravitational constant and the
self term omitted. The alternative uses the original masses. -/
@[expose] public section
noncomputable section
namespace Four
open Tilt Set
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem acceleration_formula (G : ℝ) (m : ι → ℝ) (x : Row ι ℝ) (i : ι) :
    force (fun j => G*m j) x i = ∑ j ∈ Finset.univ.erase i,
      ((G*m j) / (√((x j-x i) ⬝ᵥ (x j-x i)))^3) • (x j - x i) := by
  rw [force,← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [sub_self,smul_zero,add_zero,len,root_real,div_eq_mul_inv,inv_pow]

theorem newton {G : ℝ} {m : ι → ℝ} {I : Set ℝ} {q v : ℝ → Row ι ℝ}
    (hG : 0<G) (hm : ∀ i, 0<m i) (op : IsOpen I) (conn : IsPreconnected I)
    (h : ∀ t ∈ I, Apart (q t)) (dq : ∀ t ∈ I, HasDerivAt q (v t) t)
    (dv : ∀ t ∈ I, ∀ i, HasDerivAt (fun u => v u i)
      (∑ j ∈ Finset.univ.erase i, ((G*m j) / (√((q t j-q t i) ⬝ᵥ (q t j-q t i)))^3)
        • (q t j - q t i)) t) :
    Physical (fun j => G*m j) I q v := by
  refine ⟨fun j => mul_pos hG (hm j),op,conn,h,dq,fun t ht => hasDerivAt_pi.mpr ?_⟩
  intro i
  rw [acceleration_formula]
  exact dv t ht i

theorem moving_plane {G : ℝ} {m : Label → ℝ} {I : Set ℝ} {q v : ℝ → Row Label ℝ}
    (hG : 0<G) (hm : ∀ i, 0<m i) (op : IsOpen I) (conn : IsPreconnected I)
    (h : ∀ t ∈ I, Apart (q t)) (dq : ∀ t ∈ I, HasDerivAt q (v t) t)
    (dv : ∀ t ∈ I, ∀ i, HasDerivAt (fun u => v u i)
      (∑ j ∈ Finset.univ.erase i, ((G*m j) / (√((q t j-q t i) ⬝ᵥ (q t j-q t i)))^3)
        • (q t j - q t i)) t) (np : ¬ Plane I q) :
    Affine I q ↔ Parallelogram m I q v := by
  constructor
  · intro a
    obtain ⟨i,j,k,l,f,r,s,w⟩ := ((newton hG hm op conn h dq dv).drift_affine_iff np).mp a
    exact ⟨i,j,k,l,f,mul_left_cancel₀ hG.ne' r,mul_left_cancel₀ hG.ne' s,w⟩
  exact Parallelogram.affine

end Four
