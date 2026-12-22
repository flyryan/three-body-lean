import LogShearFinal

/-! Integer tests for linear independence on a whole dyadic matrix box. -/
namespace Three.OffsetRank
noncomputable section
open Finset
variable {X : Fin 8 → Fin 8 → ℝ} {P B L H : Fin 8 → Fin 8 → ℤ} {i k : Fin 8}


abbrev Table := Fin 8 → Fin 8 → ℤ
abbrev RealTable := Fin 8 → Fin 8 → ℝ
def unit : ℤ := 2^64
def ratio : ℤ := 2^512
def scale : ℤ := unit*ratio
def target (i k : Fin 8) : ℤ := if i=k then unit*unit else 0

def boxes (L H : Table) (X : RealTable) : Prop :=
  ∀ i j, (L i j : ℝ) ≤ (scale : ℝ)*X i j ∧ (scale : ℝ)*X i j ≤ (H i j : ℝ)
def bounds (L H P : Table) : Prop :=
  ∀ i j, (P i j-1)*ratio ≤ L i j ∧ H i j ≤ (P i j+1)*ratio

def residual (P B : Table) (i k : Fin 8) : ℤ :=
  |(∑ j, P i j * B j k) - target i k| + ∑ j, |B j k|

def test (P B : Table) : Prop :=
  ∀ i k, 16*residual P B i k ≤ unit*unit

lemma close (b : bounds L H P) (h : boxes L H X) (i j : Fin 8) :
    |(unit:ℝ)*X i j - (P i j:ℝ)| ≤ 1 := by
  obtain ⟨v,w⟩ := h i j
  obtain ⟨r,s⟩ := b i j
  have d : 0 < (ratio:ℝ) := by unfold ratio; positivity
  have a : ((P i j:ℝ)-1)*(ratio:ℝ) ≤ (scale:ℝ)*X i j :=
    le_trans (by exact_mod_cast r) v
  have c : (scale:ℝ)*X i j ≤ ((P i j:ℝ)+1)*(ratio:ℝ) :=
    le_trans w (by exact_mod_cast s)
  rw [scale, Int.cast_mul,mul_right_comm] at a c
  exact abs_le.mpr (by constructor <;> linarith [le_of_mul_le_mul_right a d,le_of_mul_le_mul_right c d])

end
end Three.OffsetRank
