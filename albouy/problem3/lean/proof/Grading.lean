import FreeMotion
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! A small grading interface for velocity calculations. -/
namespace Three
noncomputable section
open MvPolynomial
variable {K : Type*} [Field K]

abbrev HC (n : ℕ) (p : Poly K) := homogeneousComponent n p
abbrev Hom (n : ℕ) (p : Poly K) := p.IsHomogeneous n

lemma homzero (n : ℕ) : Hom n (0:Poly K) := isHomogeneous_zero _ _ _
lemma homhc (n : ℕ) (p : Poly K) : Hom n (HC n p) := homogeneousComponent_isHomogeneous _ _
lemma hc_zero (p : Poly K) {n : ℕ} (lt : p.totalDegree<n) : HC n p=0 :=
  homogeneousComponent_eq_zero _ _ lt
lemma hc_hom {p : Poly K} {m : ℕ} (hp : Hom m p) (n : ℕ) :
    HC n p=if n=m then p else 0 :=
  homogeneousComponent_of_mem (show p ∈ homogeneousSubmodule Idx K m from hp)

lemma deg_cut (p : Poly K) {n : ℕ} (hn : p.totalDegree ≤ n) (z : HC n p=0)
    (nz : p≠0) : p.totalDegree<n := by
  have pos : 0<n := by
    by_contra! bad
    have e := totalDegree_eq_zero_iff_eq_C.mp (show p.totalDegree=0 by omega)
    rw [show n=0 by omega,HC,homogeneousComponent_zero] at z
    exact nz (e.trans z)
  apply Finset.sup_lt_iff pos |>.mpr
  intro m hm
  have le : m.degree ≤ n := (le_totalDegree hm).trans hn
  change m.degree < n
  apply lt_of_le_of_ne le
  intro t
  have c := congrArg (fun a : Poly K => a.coeff m) z
  simp [HC,coeff_homogeneousComponent,t] at c
  exact mem_support_iff.mp hm c

lemma top_nz {p : Poly K} (np : p≠0) : HC p.totalDegree p≠0 :=
  fun z => lt_irrefl _ (deg_cut p le_rfl z np)

lemma hom_induct {M : ℕ → Poly K → Prop}
    (z : ∀ n, M n 0)
    (add : ∀ n p q, M n p → M n q → M n (p+q))
    (mono : ∀ (m : Idx →₀ ℕ) (a : K), M m.degree (monomial m a))
    {p : Poly K} {n : ℕ} (hp : Hom n p) : M n p := by
  classical
  suffices ∀ s : Finset (Idx →₀ ℕ), s ⊆ p.support →
      M n (∑ m ∈ s, monomial m (p.coeff m)) by
    have r := this p.support (fun _ h => h)
    rw [←p.as_sum] at r
    exact r
  intro s
  induction s using Finset.induction_on with
  | empty => intro;rw [Finset.sum_empty];exact z _
  | @insert m s e ih =>
    intro sub
    rw [Finset.sum_insert e]
    have mm : m.degree=n := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (mem_support_iff.mp (sub (Finset.mem_insert_self _ _)))
    apply add
    · rw [←mm]
      exact mono _ _
    · exact ih (fun i hi => sub (Finset.mem_insert_of_mem hi))

lemma expand (p : Poly K) (n : ℕ) (h : p.totalDegree≤n) :
    (∑ j ∈ Finset.range (n+1), HC j p)=p := by
  have e := Finset.sum_subset (f:=fun i => HC i p)
    (Finset.range_mono (Nat.add_le_add_right h 1))
    (fun i _ hi => hc_zero p (by simp only [Finset.mem_range] at hi;omega))
  exact e.symm.trans (sum_homogeneousComponent p)

lemma degree_via_components {p : Poly K} {n : ℕ}
    (zero : ∀ k>n, HC k p=0) : p.totalDegree ≤ n := by
  by_contra! h
  apply top_nz (p:=p) _ (zero _ h)
  intro e
  simp [e] at h

lemma component_eq (p q : Poly K) (eq : ∀ n, HC n p=HC n q) : p=q := by
  have z : p-q=0 := by
    by_contra ne
    apply top_nz ne
    unfold HC at eq ⊢
    rw [map_sub,eq _,sub_self]
  exact sub_eq_zero.mp z

lemma linear_split {p : Poly K} (h : p.totalDegree ≤ 1) :
    p=C (p.coeff 0)+HC 1 p := by
  simpa [Finset.sum_range_succ,HC] using (expand p 1 h).symm

lemma HC_C_succ (a : K) (n : ℕ) : HC (n+1) (C a : Poly K)=0 :=
  hc_zero _ (by simp)

lemma hom_inc {D : Poly K → Poly K} (hd : ∀ f g, D (f+g)=D f+D g)
    (hz : D 0=0) (hom : ∀ n p, Hom n p → Hom (n+1) (D p))
    (p : Poly K) (n : ℕ) : HC (n+1) (D p)=D (HC n p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    unfold HC at *
    rw [hd,map_add,map_add,hd,hp,hq]
  | monomial m a =>
    have h : Hom m.degree (monomial m a) := isHomogeneous_monomial _ rfl
    rw [hc_hom (hom _ _ h),hc_hom h]
    by_cases eq : n=m.degree <;> simp [eq,hz]

lemma hom_dec {D : Poly K → Poly K} (hd : ∀ f g, D (f+g)=D f+D g)
    (hz : D 0=0) (hc : ∀ p, Hom 0 p → D p=0)
    (hom : ∀ n p, Hom (n+1) p → Hom n (D p))
    (p : Poly K) (n : ℕ) : HC n (D p)=D (HC (n+1) p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    unfold HC at *
    rw [hd,map_add,map_add,hd,hp,hq]
  | monomial m a =>
    have h : Hom m.degree (monomial m a) := isHomogeneous_monomial _ rfl
    cases e : m.degree with
    | zero =>
      rw [e] at h
      rw [hc _ h,hc_hom h];simp [HC,hz]
    | succ k =>
      rw [e] at h
      rw [hc_hom (hom _ _ h),hc_hom h]
      by_cases eq : n=k <;> simp [eq,hz]
end
end Three
