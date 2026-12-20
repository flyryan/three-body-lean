module

public import LineGuard.Reduce

@[expose] public section
noncomputable section
namespace LineGuard
open IsLocalRing

/-! For the central branch the same residue computation applies to
an uneven rational example and to arbitrary independent mass ratios. -/

variable {x y l b c d : ℝ}

def Chart (x y l b c d : ℝ) : Prop :=
  ∃ (A : ValuationSubring ℝ) (p : CharP (FieldAt A) 67), @PlaneAt A p x y l b c d

theorem Centrality.chart (p : Centrality x y l 195 b c d)
    (hm : AlgebraicIndependent ℚ ![b/195,c/195,d/195]) : Chart x y l b c d := by
  obtain ⟨A,h,hr⟩:=prescribe (p.generic hm) ![3,6,8]
  have k (i : Fin 3) : Red A (![x,y,l] i) ((![3,6,8] i : ℕ) : F) := by
    unfold Red
    rw [map_natCast]
    exact hr i
  exact ⟨A,h,p.residue (k 0) (k 1) (k 2)⟩

theorem sample : Centrality 3 6 8 195 52 21 780 ∧ Chart 3 6 8 52 21 780 := by
  obtain ⟨A,h⟩ := one_place
  have p : Centrality 3 6 8 195 52 21 780 := by constructor <;> norm_num
  exact ⟨p,A,h,p.residue (.nat 3) (.nat 6) (.nat 8)⟩

end LineGuard
