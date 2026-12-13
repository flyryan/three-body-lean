module

public import ThreeBody.SpatialProduct
public import ThreeBody.SpaceArithTable

/-! # Arbitrarily accurate integer arithmetic for the series -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

def lit (q : ℚ) : Name := fun n => point n q
def add (v w : Name) : Name := fun n => plus (v n) (w n)
def sub (v w : Name) : Name := fun n => minus (v n) (w n)
def mul (v w : Name) : Name := fun n => times n (v n) (w n)
def streams : Ops Name := ⟨lit,add,sub,mul⟩

variable {x y : ℝ} {v w : Name}

lemma literal (q : ℚ) : Rep (lit q) q :=
  ⟨fun n => point_ok n q,by simpa only [lit,point,read_one] using gap_zero⟩

lemma Rep.add (hv : Rep v x) (hw : Rep w y) : Rep (Enclosures.add v w) (x+y) := by
  refine ⟨fun n => (hv.holds n).add (hw.holds n),?_⟩
  simpa only [Enclosures.add,plus,read_add,add_zero] using hv.small.add hw.small

lemma Rep.sub (hv : Rep v x) (hw : Rep w y) : Rep (Enclosures.sub v w) (x-y) := by
  refine ⟨fun n => (hv.holds n).sub (hw.holds n),?_⟩
  simpa only [Enclosures.sub,minus,read_add,add_zero] using hv.small.add hw.small

lemma Rep.mul (hv : Rep v x) (hw : Rep w y) : Rep (Enclosures.mul v w) (x*y) := by
  have ha (n : ℕ) := (hv.holds n).product (hw.holds n)
  refine ⟨fun n => (ha n).shorten,?_⟩
  have hs : Tendsto (fun n => read (n+n) (product (v n) (w n)).rad + 2*gap n)
      atTop (𝓝 0) := by
    simpa only [product,read_add,read_mul,read_abs,mul_zero,zero_mul,add_zero] using
      (((hv.small.mul hw.small).add (hv.center.abs.mul hw.small)).add
        (hv.small.mul hw.center.abs)).add (gap_zero.const_mul 2)
  refine squeeze_zero (fun n => (ha n).shorten.nonneg) (fun n => ?_) hs
  simp only [Enclosures.mul,times,read_short]
  exact add_le_add_left (read_div n n _).1 _

theorem streams_model : Models streams Rep where
  literal := literal
  add := Rep.add
  sub := Rep.sub
  mul := Rep.mul

/-- It is enough to evaluate each input once, then work on concrete integers. -/
theorem specialize (n : ℕ) : Morphism streams (fixed n) (fun v => v n) :=
  ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

end ThreeBody.Space.Enclosures
