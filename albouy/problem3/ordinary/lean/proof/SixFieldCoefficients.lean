import SixFieldRank

/-! The countable coefficient ring and the monomials fixed by every scalar variation. -/
namespace Three.SixField
noncomputable section
open Symmetry RealPhase RealPhase.Data
variable {m : Data} {h η : ℝ} {ℓ : V ℝ} {δ : ℝ → ℝ} {D : Phase → Phase}
  {P J : Ideal Phase} {S : Set Snapshot}


def small (m : Data) (h : ℝ) (ℓ : V ℝ) := Subring.closure
  (Set.range symbols ∪ sc '' {x | IsAlgebraic (base m h ℓ) x})

def descended (m : Data) (h : ℝ) (ℓ : V ℝ) (P : Ideal Phase) : Ideal Phase :=
  Ideal.span {f∈P | f∈small m h ℓ}

abbrev Power := Symbols →₀ ℕ
def monomial (i : Power) : Phase := ∏ j, symbols j ^ i j

lemma small_monomial (m : Data) (h : ℝ) (ℓ : V ℝ) (i : Power) :
    monomial i∈small m h ℓ := by
  apply Subring.prod_mem
  intro j _
  exact Subring.pow_mem _ (Subring.subset_closure (Or.inl (Set.mem_range_self j))) _

lemma constant {x : ℝ} (e : IsAlgebraic (base m h ℓ) x) :
    sc x∈small m h ℓ :=
  Subring.subset_closure (Or.inr ⟨x,e,rfl⟩)

variable (a : m.Transformation δ 0 0 0 0 D)
include a

lemma immobile (j : Symbols) : D (symbols j)=0 := by
  rcases j with j|j|j|j
  · exact position_fixed a j
  · exact a.fixed_v j
  · exact var_zero a.law (position_fixed a) (ix j)
  exact inv_zero a.law (var_zero a.law (position_fixed a) (ix j))

lemma monomial_fixed (i : Power) : D (monomial i)=0 := by
  have b : monomial i ∈ a.law.ker := by
    apply Subring.prod_mem
    intro j _
    exact Subring.pow_mem _ (immobile a j) _
  exact b

end
end Three.SixField
