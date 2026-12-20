module

public import RealPatch.Witness
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
namespace RealPatch
open Set Filter Topology

open MvPolynomial

variable {α ι : Type} {W : Window α} {f g : α → ℝ} {a b : ℝ}

namespace Window
theorem sends.ne (h : W.sends f a) (k : W.sends g b) (e : ∀ x,f x≠g x) : a≠b := by
  intro he
  obtain ⟨x,z⟩:=((h.eq k).mp he).exists
  exact e x z

theorem sends.nz (h : W.sends f a) (e : ∀ x, f x≠0) : a≠0 := h.ne W.zero e

theorem sends.nonnegative (h : W.sends f a) (t : W.present (fun x=>√(f x)))
    (p : ∀ x,0≤f x) : 0≤a := by
  obtain ⟨r,e⟩:=W.value t
  have eq:=(e.pow 2).matches h (fun x=>Real.sq_sqrt (p x))
  exact eq ▸ sq_nonneg r

theorem sends.positive (h : W.sends f a) (t : W.present (fun x=>√(f x)))
    (p : ∀ x,0<f x) : 0<a :=
  lt_of_le_of_ne (h.nonnegative t (fun x=>(p x).le)) (h.nz (fun x=>(p x).ne')).symm

theorem sends.sum {σ : Type} {f : α→σ→ℝ} {g : σ→ℝ}
    (s : Finset σ) (h : ∀ i, W.sends (fun a=>f a i) (g i)) :
    W.sends (fun a=>∑ i ∈ s, f a i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using W.zero
  | insert i t e ih =>
    simp only [Finset.sum_insert e]
    exact (h i).add ih

theorem sends.test {x : α→ι→ℝ} {y : ι→ℝ}
    (h : ∀ i,W.sends (fun a=>x a i) (y i)) (p : MvPolynomial ι ℚ) :
    W.sends (fun a=>aeval (x a) p) (aeval y p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp only [aeval_C];exact W.rat r
  | add p q hp hq => simp only [map_add];exact hp.add hq
  | mul_X p i hp => simp only [map_mul,aeval_X];exact hp.mul (h i)

end Window

/-- Uniform polynomial obstruction. The input labels and auxiliary functions
are arbitrary. No openness, compactness or definability of the solution set
is needed. To show that all observed tuples satisfy one nonzero polynomial,
it suffices to rule out independence after taking an arbitrary real
evaluation of the finite list of auxiliary quantities and observations. -/
theorem uniform [Finite ι] (w : α→ι→ℝ) {S : Set (α→ℝ)} (hf : S.Finite)
    (test : ∀ (W : Window α), (∀ f∈S, W.present f) →
      ∀ y : ι→ℝ, (∀ i, W.sends (fun a=>w a i) (y i)) →
        AlgebraicIndependent ℚ y → False) :
    ∃ p : MvPolynomial ι ℚ, p≠0 ∧ ∀ a, aeval (w a) p=0 := by
  classical
  by_contra hn
  have h : ∀ p : MvPolynomial ι ℚ, p≠0 → ∃ a, aeval (w a) p≠0 := by
    intro p hp
    by_contra! z
    exact hn ⟨p,hp,z⟩
  obtain ⟨l,d⟩:=generic_filter w h
  obtain ⟨K,u,⟨o⟩⟩:=small ((hf.union (finite_range (fun i a=>w a i))).image (lift l))
  let W : Window α:=⟨l,K,o⟩
  have e : ∀ f∈S,W.present f:=fun f j=>u ⟨f,Or.inl j,rfl⟩
  have v (i : ι) : W.present (fun a=>w a i) := u ⟨_,Or.inr ⟨i,rfl⟩,rfl⟩
  choose y hy using fun i=>W.value (v i)
  apply test W e y hy
  refine algebraicIndependent_iff.mpr (fun p k=>?_)
  by_contra z
  have h₁ := ((Window.sends.test hy p).eq W.zero).mp k
  obtain ⟨a,n,b⟩ := ((d p z).and h₁).exists
  exact n b

end RealPatch
