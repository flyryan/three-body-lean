module

public import Four.Rank

/-! An instantaneous tilt forces a varying normalized shape. -/
@[expose] public section
noncomputable section
namespace Four
open Tilt
open scoped Matrix
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Fintype ι] [Roots F] {D : Derivation ℤ F F} {q : Row ι F}
    {m : ι → F} {r : F} {e f n : V F}

theorem Shape.still_plane (t : Shape D q r e f n) (s : Flow D q m) : ¬Leaves D q := by
  intro L
  have hn := t.normal s L.wide
  obtain ⟨i,j,k,l,h⟩ := L
  have pos := ((t.constant i l).projections t.frame).2.2
  rw [smul_dotProduct,smul_eq_mul] at pos
  have g := (mul_eq_zero.mp pos).resolve_left (inv_ne_zero t.pos.ne')
  have d := diffOrth D _ _ g
  rw [diffV_sub,hn,dotProduct_zero,neg_zero] at d
  obtain ⟨a,_,b,_,p⟩ := (t.constant i j).decode t.pos.ne'
  obtain ⟨c,_,u,_,z⟩ := (t.constant i k).decode t.pos.ne'
  apply h
  rw [p,z,chart_cross,map_smul,map_smul,LinearMap.smul_apply,t.frame.top,
      smul_dotProduct,smul_dotProduct,smul_dotProduct,dotProduct_comm n,d,
      smul_zero,smul_zero,smul_zero]

theorem Flow.change (s : Flow D q m) (u : Leaves D q) : Change D q := by
  intro x y a b t
  by_contra! h
  obtain ⟨r,e,f,n,z⟩ := t.shape h.1 h.2
  exact z.still_plane s u

theorem moving {q : Row Label F} {m a b : Label → F} {x y : V F}
    (s : Flow D q m) (u : Leaves D q) (t : Chart D q x y a b) :
    ∃ i j k l, All i j k l ∧ m i = m k ∧ m j = m l ∧
      q i + q k = q j + q l ∧
      diffV D (q i) + diffV D (q k) = diffV D (q j) + diffV D (q l) :=
  s.changing t u.wide (s.change u)

end Four
