import ManyRatesFinal

/-! A coefficient in front of an observable acts by its value at the first surviving derivative. -/
namespace Three.Window
noncomputable section
open Symmetry RealPhase RealPhase.Data RealPhase.Data.Trace
variable {A B : Type} [CommRing A] [Field B] {D : A → A} {ψ : A →+* B} {J : Ideal A}
  {ι σ : Type} [Fintype ι] [Fintype σ] {n s : ℕ} {f x : A}


def jet (D : A → A) (ψ : A →+* B) (n : ℕ) (f : A) := ψ (D^[n] f)
def quiet (D : A → A) (ψ : A →+* B) (n : ℕ) (f : A) := ∀ j<n, jet D ψ j f=0

lemma jet_product (d : Law D) (h : quiet D ψ n f) (a : A) :
    jet D ψ n (a*f)=ψ a*jet D ψ n f := by
  induction n generalizing a f with
  | zero => exact map_mul ψ a f
  | succ n ih =>
    have t : quiet D ψ n f := fun j v => h j (by omega)
    have q : quiet D ψ n (D f) := fun j v => h (j+1) (by omega)
    have b : jet D ψ (n+1) (a*f)=jet D ψ n (D a*f)+jet D ψ n (a*D f) := by
      unfold jet
      rw [Function.iterate_succ_apply,prodD d,add_iter d,map_add]
    rw [b,ih t,ih q,h n (by omega),mul_zero,zero_add]
    rfl

omit [Fintype ι] in
lemma sum_iter (d : Law D) (n : ℕ) (f : ι → A) (s : Finset ι) :
    D^[n] (∑ i∈s, f i) = ∑ i∈s, D^[n] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Function.iterate_fixed d.zero,Finset.sum_empty]
  | @insert i s t h => rw [Finset.sum_insert t,add_iter d,h,Finset.sum_insert t]

end
end Three.Window
