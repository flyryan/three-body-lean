import SixFieldCoefficients

/-! Shortening a polynomial relation by eliminating one real coefficient. -/
namespace Three.SixField
noncomputable section
open Symmetry RealPhase RealPhase.Data
variable {m : Data} {h η : ℝ} {ℓ : V ℝ} {δ : ℝ → ℝ} {D : Phase → Phase}
  {P J : Ideal Phase} {S : Set Snapshot}
  {t : Finset Power} {i j : Power} {u w : Power → ℝ}


def expression (t : Finset Power) (u : Power → ℝ) : Phase :=
  ∑ i∈t, sc (u i) * monomial i

lemma even (a : m.Transformation δ 0 0 0 0 D) (t : Finset Power) (u : Power → ℝ) :
    D (expression t u)=expression t (δ ∘ u) := by
  change D^[1] (expression t u)=_
  rw [expression,Window.sum_iter a.law]
  refine Finset.sum_congr rfl fun j _ => ?_
  change D (sc (u j)*monomial j)=_
  rw [prodD a.law,a.action.real,monomial_fixed a,
    mul_zero,add_zero]
  rfl

lemma scaled (t : Finset Power) (u : Power → ℝ) (x : ℝ) :
    sc x*expression t u=expression t (fun j => x*u j) := by
  simp_rw [expression,Finset.mul_sum,map_mul,mul_assoc]

lemma difference (t : Finset Power) (u w : Power → ℝ) (x : ℝ) :
    expression t (fun j => u j-x*w j)=expression t u-sc x*expression t w := by
  simp_rw [scaled,expression,map_sub,sub_mul,Finset.sum_sub_distrib]

lemma remove (l : i∈t) (e : u i=0) : expression (t.erase i) u=expression t u := by
  classical
  rw [expression,expression,←Finset.add_sum_erase _ _ l,e,map_zero,zero_mul,zero_add]

lemma rescale (x : ℝ) (nx : x≠0)
    (k : expression t (fun j => u j / x)∈P) : expression t u∈P := by
  have b := P.mul_mem_left (sc x) k
  rw [scaled,show (fun j => x*(u j/x))=u from funext fun j => by
    rw [mul_comm,div_mul_cancel₀ _ nx]] at b
  exact b

lemma arithmetic (i : Power) (h₀ : u i≠0) (z : expression t u∈P)
    (r : ∀ j∈t, IsAlgebraic (base m h ℓ) (u j / u i)) :
    expression t u∈descended m h ℓ P := by
  apply rescale _ h₀
  apply Ideal.subset_span
  constructor
  · have q := P.mul_mem_left (sc (u i)⁻¹) z
    rw [scaled] at q
    simpa only [div_eq_mul_inv,mul_comm] using q
  exact Subring.sum_mem _ fun j l =>
    Subring.mul_mem _ (constant (r j l)) (small_monomial m h ℓ j)

end
end Three.SixField
