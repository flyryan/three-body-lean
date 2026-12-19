module

public import Chords.Rebase
public import Chords.Exposed

/-! Two extreme slopes from a strictly exposed point span a corner. -/
@[expose] public section
noncomputable section
namespace Chords
open Four Tilt Finset
open scoped Matrix
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {D : Derivation ℤ F F} {q : Row ι F}
  {x y m z : ι → F} {a b c d e f i j k l : ι} {r t : F}

variable {X Y : V F}
def det (x y : ι→F) (b i j : ι) :=
  (x i-x b)*(y j-y b)-(y i-y b)*(x j-x b)

def ray (x y : ι→F) (b : ι) (t : F) (i : ι) :=
  (x i-x b)/(t*(x i-x b)+(y i-y b))

theorem rays (h : ∀ i, i≠b → 0<t*(x i-x b)+(y i-y b)) (u : i≠b) (v : j≠b) :
    0 ≤ det x y b i j ↔ ray x y b t j ≤ ray x y b t i := by
  rw [ray,ray,div_le_div_iff₀ (h j v) (h i u),det]
  constructor <;> intro e <;> linarith

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem area (g : Chart D q X Y x y) (b i j : ι) :
    (q i-q b) ⨯₃ (q j-q b) = det x y b i j • (X ⨯₃ Y) := by
  rw [g.repr i b,g.repr j b,chart_cross,det]

theorem formed (g : Chart D q X Y x y) (h : 0<det x y b a c)
    (p : ∀ i,0≤det x y b a i) (s : ∀ i,0≤det x y b i c) :
    ∃ u v,Wedge D q a b c u v := by
  have f : (q a-q b) ⨯₃ (q c-q b) ≠ 0 := by
    rw [area g];exact smul_ne_zero h.ne' g.free
  let u (i) := det x y b i c / det x y b a c
  let v (i) := det x y b a i / det x y b a c
  refine ⟨u,v,Wedge.construct g f ?_ (fun i => div_nonneg (s i) h.le)
    (fun i => div_nonneg (p i) h.le)⟩
  intro i
  rw [g.repr i b,g.repr a b,g.repr c b]
  ext k
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,u,v]
  field_simp
  unfold det
  ring

end Chords
