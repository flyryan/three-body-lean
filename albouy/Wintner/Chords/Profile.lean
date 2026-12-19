module

public import Chords.Bary

/-! The valuation separation gives an affine force along every pencil of parallel lines. -/
@[expose] public section
noncomputable section
namespace Chords
open Four Tilt Finset
open scoped Matrix
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Fintype ι] [Roots F] {D : Derivation ℤ F F} {q : Row ι F}
  {x y m z : ι → F} {a b c d e f i j k l : ι} {r t : F}

variable (S : SystemOn D q m) (p : Wedge D q a b c x y)
include S p
theorem Wedge.balanced (s : r∈still D) (h : Depend D q z) :
    ∑ i,z i*load m x y r i = 0 := by
  have g := p.tilt s
  have eq := h.separate S.run g (S.run.change S.leans _ _ _ _ g)
  rw [Fintype.sum_prod_type] at eq
  refine Eq.trans ?_ eq
  apply Finset.sum_congr rfl
  intro i _
  rw [load,mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change z i * (m j * part x y r i j) = if slope x y r j-slope x y r i=0 then _ else _
  simp only [part,sub_eq_zero]
  split
  · next t =>
      have f := g.repr j i
      change q j - q i = _ + (slope x y r j-slope x y r i) • _ at f
      rw [t,sub_self,zero_smul,add_zero] at f
      dsimp only [kick,gap]
      rw [f,scaled (free_left g.free)]
      ring
  rw [mul_zero,mul_zero]

theorem Wedge.profile (s : r∈still D) :
    ∃ u v:F, ∀ i,load m x y r i = load m x y r b + u*x i + v*y i := by
  classical
  let f := load m x y r
  refine ⟨f a-f b, f c-f b,fun i => ?_⟩
  have e := Wedge.balanced S p s (p.relation i)
  rw [basis_sum] at e
  dsimp only [f]
  linear_combination e

end Chords
