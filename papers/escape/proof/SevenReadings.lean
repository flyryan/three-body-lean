import SevenWeights

/-! Measure a polynomial in quantities fixed by every variation of the inputs' constants. -/
namespace Three.Seven
noncomputable section
open Symmetry RealPhase RealPhase.Data _root_.Three.SixField
variable {m : Data} {h η : ℝ} {ℓ : V ℝ} {δ : ℝ → ℝ} {D : Phase → Phase}
  {P J : Ideal Phase} {S : Set Snapshot}
  {Q : Ideal Phase} {n : ℕ} {r : Snapshot}
  {ι : Type} {v : ι → Phase} {y : ι → ℝ}


def measured (m : Data) (h : ℝ) (ℓ : V ℝ) (v : ι → Phase) :=
  ∀ (η : ℝ) (δ : ℝ → ℝ) (D : Phase → Phase), Parameter.Large η δ →
    SixField.frozen m h ℓ δ → m.Transformation δ 0 0 0 0 D → ∀ i, D (v i)=0

abbrev W (ι : Type) := ι →₀ ℕ
def value (v : ι → Phase) (i : W ι) : Phase := i.prod fun k b => v k ^ b
def combination (v : ι → Phase) (t : Finset (W ι)) (u : W ι → ℝ) : Phase :=
  ∑ i∈t, sc (u i)*value v i

variable {t : Finset (W ι)} {u : W ι → ℝ} {i : W ι}

lemma vary (a : m.Transformation δ 0 0 0 0 D) (w : ∀ i, D (v i)=0) :
    D (combination v t u) = combination v t (δ ∘ u) := by
  change D^[1] _=_
  rw [combination,combination,Window.sum_iter a.law]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : value v j ∈ a.law.ker := by
    apply Subring.prod_mem
    intro i _
    exact Subring.pow_mem _ (w _) _
  change D (sc (u j)*value v j)=_
  rw [prodD a.law,a.action.real,show D (value v j)=0 from e,mul_zero,add_zero]
  rfl

lemma scale (i : W ι) (z : combination v t u∈P) :
    combination v t (fun j => u j/u i)∈P := by
  have b := P.mul_mem_left (sc (u i)⁻¹) z
  rw [combination,Finset.mul_sum] at b
  convert b using 1
  apply Finset.sum_congr rfl
  intro j _
  rw [←mul_assoc,←map_mul,mul_comm (u i)⁻¹]
  rfl

open scoped Classical

lemma erase (l : i∈t) (e : u i=0) (z : combination v t u∈P) :
    combination v (t.erase i) u∈P := by
  rw [combination,←Finset.add_sum_erase _ _ l,e,map_zero,zero_mul,zero_add] at z
  exact z

end
end Three.Seven
