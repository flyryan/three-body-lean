module

public import LineCensus.Scaling
public import Beam.CrossSection
public import Compass.Criterion

@[expose] public section
noncomputable section
namespace LineCensus
open Four Tilt Horizon Compass Set Filter Topology
open scoped Matrix Classical

open Beam
variable {ι : Type} [Fintype ι] {m : ι→ℝ} {u : Row ι ℝ} {e : V ℝ}

omit [Fintype ι] in
theorem span (l : Line e u) (w : e ⬝ᵥ e=1) (i j : ι) :
    len (u i-u j)=|angle u e i-angle u e j| := by
  rw [l,len,smul_dotProduct,dotProduct_smul,w,smul_eq_mul,smul_eq_mul,mul_one,←sq,
    root_real,Real.sqrt_sq_eq_abs]

theorem drawn (l : Line e u) (w : e ⬝ᵥ e=1) (m : ι→ℝ) (i : ι) :
    force m u i ⬝ᵥ e=draw m (angle u e) i := by
  rw [force,sum_dotProduct,draw]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_dotProduct,smul_eq_mul,span l w,l j i,smul_dotProduct,smul_eq_mul,w,radial]
  simp only [div_eq_mul_inv,←inv_pow]
  ring

theorem steady_iff (l : Line e u) (w : e ⬝ᵥ e=1) (m : ι→ℝ) :
    (∃ κ, Steady m (angle u e) κ) ↔ ¬Independent m u := by
  rw [Independent,not_not]
  constructor
  · rintro ⟨κ,s⟩
    refine ⟨-κ,fun i j=>?_⟩
    rw [l.field m j i,l j i,smul_smul]
    congr 1
    have b:=s i j
    unfold defect at b
    rw [show angle (force m u) e=draw m (angle u e) by funext i;exact drawn l w m i]
    linarith
  rintro ⟨a,b⟩
  refine ⟨-a,fun i j=>?_⟩
  have c:=congrArg (fun p : V ℝ=>p ⬝ᵥ e) (b i j)
  simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul,drawn l w] at c
  unfold defect
  change draw m (angle u e) j-draw m (angle u e) i=a*(angle u e j-angle u e i) at c
  linarith

lemma Steady.permutation {X : ι→ℝ} {κ : ℝ} (h : Steady m X κ)
    (π : Equiv.Perm ι) : Steady (m ∘ π) (X ∘ π) κ := by
  have a (i : ι) : draw (m ∘ π) (X ∘ π) i=draw m X (π i) :=
    Equiv.sum_comp π (fun j=>m j*radial (X j-X (π i)))
  intro i j
  unfold defect
  rw [a,a]
  exact h (π i) (π j)

lemma Steady.reflect {X : ι→ℝ} {κ : ℝ} (h : Steady m X κ) :
    Steady m (fun i=> -X i) κ := by
  have a (i : ι) : draw m (fun j=> -X j) i= -draw m X i := by
    rw [draw,draw,←Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _=>?_
    rw [show -X j- -X i=-(X j-X i) by ring,radial_neg,mul_neg]
  intro i j
  have v:=h i j
  unfold defect at v ⊢
  rw [a,a]
  linarith

end LineCensus
