module

public import Chords.View

/-! Choose a strictly supporting functional by a finite lexicographic argument. -/
@[expose] public section
noncomputable section
namespace Chords
open Four Tilt Finset
open scoped Matrix
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {D : Derivation ℤ F F} {q : Row ι F}
  {x y m z : ι → F} {a b c d e f i j k l : ι} {r t : F}

variable [Fintype ι] [Nonempty ι]

theorem strict_min (h : ∀ i j, x i=x j → y i=y j → i=j) :
    ∃ b,∃ t:F, ∀ i, i≠b → 0<t*(x i-x b)+(y i-y b) := by
  obtain ⟨a,_,p⟩ := exists_min_image univ x univ_nonempty
  have mem : a∈univ.filter (fun i => x i=x a) := by simp
  obtain ⟨b,hb,k⟩ := exists_min_image _ y ⟨a,mem⟩
  have ab := (mem_filter.mp hb).2
  let r (i) := (y b-y i)/(x i-x b)
  obtain ⟨s,_,g⟩ := exists_max_image univ r univ_nonempty
  refine ⟨b,r s+1,fun i n => ?_⟩
  rcases (p i (mem_univ i)).eq_or_lt with e|e
  · have l := e.symm.trans ab.symm
    have f : y b≤y i := k i (mem_filter.mpr ⟨mem_univ _,e.symm⟩)
    rw [l,sub_self,mul_zero,zero_add]
    exact sub_pos.mpr (f.lt_of_ne fun eq => n (h i b l eq.symm))
  have z : 0<x i-x b := sub_pos.mpr (ab.trans_lt e)
  have f : (y b-y i)/(x i-x b) < r s + 1 :=
    lt_of_le_of_lt (g i (mem_univ _)) (lt_add_one _)
  linarith [(div_lt_iff₀ z).mp f]

end Chords
