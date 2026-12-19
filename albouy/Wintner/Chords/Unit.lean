module

public import Chords.Double
public import Chords.Box

/-! Every horizontal two-point row has the same mass per cube of chord length. -/
@[expose] public section
noncomputable section
namespace Chords
open Four Tilt Finset
open scoped Matrix
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {D : Derivation ℤ F F} {q : Row ι F}
  {x y m z : ι → F} {a b c d e f i j k l : ι} {r t : F}

variable [Fintype ι] {u : F}

theorem Fixed.row (h : Fixed (load m x y r) x y r u)
    (g : Double x y r a b) (l : x a < x b) :
    m a+m b = u * (x b-x a)^3 := by
  have e := h a b g.same
  rw [g.change,kick,abs_of_pos (sub_pos.mpr l)] at e
  have n := (sub_pos.mpr l).ne'
  field_simp at e
  linear_combination -e

theorem parallel_unit (h : Fixed (load m x y r) x y r u)
    (g : Double x y r a b) (l : x b-x a=1) :
    m a+m b=u := by
  have z := h.row g (by linarith)
  simpa [l] using z

omit [LinearOrder F] [IsStrictOrderedRing F] [Fintype ι] in
theorem horizontal_iff :
    Double x y 0 i j ↔ y i=y j ∧ ∀ a, y a=y i → a=i ∨ a=j := by
  constructor
  · intro r
    simpa only [slope,zero_mul,add_zero] using And.intro r.same r.only
  intro h
  constructor
  · simpa only [slope,zero_mul,add_zero] using h.1
  simpa only [slope,zero_mul,add_zero] using h.2

variable [Roots F]
theorem Wedge.horizontal (p : Wedge D q a b c x y) (S : SystemOn D q m) :
    Fixed (load m x y 0) x y 0 (m a+m b) := by
  obtain ⟨u,t⟩ := p.fixed S (zero_mem _)
  have f : Double x y 0 b a :=
    horizontal_iff.mpr ⟨p.by0.trans p.ay.symm,
      fun i e => (p.floor S (e.trans p.by0)).symm⟩
  rw [add_comm,parallel_unit t f (by rw [p.ax,p.bx,sub_zero])]
  exact t

end Chords
