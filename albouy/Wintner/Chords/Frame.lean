module

public import Chords.Stencil
public import Four.Witness

/-! An affine frame with one of the labels as origin. -/
@[expose] public section
noncomputable section
namespace Chords
open Four Tilt Finset
open scoped Matrix
variable {F ι : Type} [Field F]
  {D : Derivation ℤ F F} {q : Row ι F}
  {x y m z : ι → F} {a b c d e f i j k l : ι} {r t : F}


theorem Model.edges (s : Model q a b c x y) (i j) :
    q i-q j=(x i-x j) • (q a-q b)+(y i-y j) • (q c-q b) := by
  calc
    _ = (q i-q b)-(q j-q b) := by abel
    _ = _ := by rw [s i,s j]; module

theorem Model.chart (s : Model q a b c x y) (w : Wide q)
    (hx : ∀ i,x i ∈ still D) (hy : ∀ i,y i ∈ still D) :
    Chart D q (q a-q b) (q c-q b) x y := by
  obtain ⟨i,j,k,h⟩ := w
  refine ⟨fun e => h ?_,hx,hy,s.edges⟩
  rw [s.edges j i,s.edges k i,chart_cross,e,smul_zero]

theorem Model.flat (s : Model q a b c x y) (i j k l) :
    ((q j-q i) ⨯₃ (q k-q i)) ⬝ᵥ (q l-q i) = 0 := by
  rw [s.edges j i,s.edges k i,s.edges l i,chart_cross,smul_dotProduct,dotProduct_add,
    dotProduct_smul,dotProduct_smul,dot_normal,dot_normal',smul_zero,smul_zero,
    zero_add,smul_zero]

theorem Model.velocity {v : Row ι F} (s : Model q a b c x y)
    (dv : ∀ i,diffV D (q i)=v i) (hx : ∀ i,D (x i)=0) (hy : ∀ i,D (y i)=0) :
    Model v a b c x y := by
  intro i
  have h := congrArg (diffV D) (s i)
  simpa only [diffV_sub,diffV_add,diffV_mul,dv,hx,hy,zero_smul,add_zero] using h

end Chords
