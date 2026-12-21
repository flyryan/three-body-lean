module

public import LineBasis.Profiles

@[expose] public section
namespace LineArea
noncomputable section
open scoped Matrix Classical
open LineJet Finset


/-! One axis of a two-parameter polynomial bound. The family can exclude
bad parameter values, provided the same polynomial works at every point
that remains. In particular the definition includes finite grids. -/
open Polynomial

structure Axis (ι : Type) where
  atPt : ι → ℝ
  step : ℕ

variable {ι : Type} {a : Axis ι} {n m k j : ℕ} {f g : ι → ℝ}

def Small (a : Axis ι) (n : ℕ) (f : ι → ℝ) :=
  ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ i, p.eval (a.atPt i) = f i

lemma Small.const (a : Axis ι) (c : ℝ) (n : ℕ) : Small a n (fun _ => c) :=
  ⟨C c,by simp,fun _ => eval_C⟩

lemma Small.linear (a : Axis ι) : Small a 1 a.atPt :=
  ⟨X,by simp, fun _ => eval_X⟩

lemma Small.congr (h : Small a n f) (e : ∀ i, f i = g i) : Small a n g :=
  funext e ▸ h

lemma Small.up (h : Small a n f) (e : n ≤ m) : Small a m f := by
  obtain ⟨p,x,r⟩ := h
  exact ⟨p,x.trans e,r⟩

lemma Small.add (h : Small a n f) (l : Small a n g) :
    Small a n (fun i => f i + g i) := by
  obtain ⟨p,x,r⟩ := h
  obtain ⟨q,y,s⟩ := l
  exact ⟨p+q,natDegree_add_le_of_degree_le x y,fun i => by rw [eval_add,r,s]⟩

lemma Small.mul (h : Small a n f) (l : Small a m g) :
    Small a (n+m) (fun i => f i * g i) := by
  obtain ⟨p,x,r⟩ := h
  obtain ⟨q,y,s⟩ := l
  exact ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add x y),fun i => by rw [eval_mul,r,s]⟩

lemma Small.scale (h : Small a n f) (c : ℝ) : Small a n (fun i=>c*f i) := by
  simpa only [zero_add] using (Small.const a c 0).mul h

lemma Small.sub (h : Small a n f) (l : Small a n g) :
    Small a n (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg,neg_one_mul] using h.add (l.scale (-1))

lemma Small.pow (h : Small a n f) (j : ℕ) : Small a (n*j) (fun i=>f i^j) := by
  induction j with
  | zero => simpa using Small.const a 1 0
  | succ j ih => simpa only [pow_succ,Nat.mul_succ] using ih.mul h

/-- A coefficient of order n along a basis vector of weight k has
remaining degree n−k. Negative remaining degree means identically zero. -/
structure Grade (a : Axis ι) (n k : ℕ) (f : ι → ℝ) : Prop where
  bound : Small a (a.step*(n-k)) f
  early : n < k → ∀ i, f i = 0

lemma Grade.zero (a : Axis ι) (n k : ℕ) : Grade a n k (fun _=>0) :=
  ⟨Small.const _ _ _,fun _ _=>rfl⟩

lemma Grade.const (a : Axis ι) (c : ℝ) (l : k ≤ n) : Grade a n k (fun _=>c) :=
  ⟨Small.const _ _ _,by omega⟩

lemma Grade.congr (h : Grade a n k f) (e : ∀ i, f i = g i) : Grade a n k g :=
  funext e ▸ h

lemma Grade.move (h : Grade a n k f) (e : n+j ≤ m+k) : Grade a m j f :=
  ⟨h.bound.up (Nat.mul_le_mul_left _ (by omega)),fun _ => h.early (by omega)⟩

lemma Grade.add (h : Grade a n k f) (l : Grade a n k g) :
    Grade a n k (fun i => f i + g i) :=
  ⟨h.bound.add l.bound, fun t i=>by rw [h.early t,l.early t,add_zero]⟩

lemma Grade.sub (h : Grade a n k f) (l : Grade a n k g) :
    Grade a n k (fun i => f i - g i) :=
  ⟨h.bound.sub l.bound, fun t i=>by rw [h.early t,l.early t,sub_zero]⟩

lemma Grade.mul (h : Grade a n k f) (l : Grade a m j g) :
    Grade a (n+m) (k+j) (fun i => f i * g i) := by
  by_cases b : n<k
  · exact (Grade.zero _ _ _).congr fun i=>by rw [h.early b,zero_mul]
  by_cases c : m<j
  · exact (Grade.zero _ _ _).congr fun i=>by rw [l.early c,mul_zero]
  refine ⟨(h.bound.mul l.bound).up ?_, by omega⟩
  rw [←Nat.left_distrib,show n-k+(m-j)=n+m-(k+j) by omega]

lemma Grade.scale (h : Grade a n k f) (c : ℝ) : Grade a n k (fun i=>c*f i) := by
  simpa only [zero_add] using (Grade.const a c (le_refl 0)).mul h

lemma Grade.sum {τ : Type} (s : Finset τ) (r : ι → τ → ℝ)
    (h : ∀ k'∈s, Grade a n k (fun i=>r i k')) :
    Grade a n k (fun i=>∑ j∈s,r i j) := by
  induction s using Finset.induction_on with
  | empty => simpa using Grade.zero a n k
  | @insert x s t ih =>
    simp only [sum_insert t]
    exact (h x (mem_insert_self _ _)).add (ih fun j z=>h j (mem_insert_of_mem z))

end

end LineArea
