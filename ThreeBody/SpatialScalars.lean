module

public import ThreeBody.SpatialReciprocal
public import ThreeBody.SpatialRadical

/-! # The real values represented by executable numbers -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

theorem Rep.unique {v : Name} {x y : ℝ} (hx : Rep v x) (hy : Rep v y) : x = y :=
  tendsto_nhds_unique hx.center hy.center

namespace Number

noncomputable def val (a : Number) := a.valid.choose

theorem rep (a : Number) : Rep a.data a.val := a.valid.choose_spec

lemma val_eq {a : Number} {x : ℝ} (h : Rep a.data x) : a.val = x :=
  a.rep.unique h

@[simp] lemma val_known (q : ℚ) : (known q).val = q := val_eq (literal q)

@[simp] lemma val_plus (a b : Number) : (a.plus b).val = a.val + b.val :=
  val_eq (a.rep.add b.rep)

@[simp] lemma val_minus (a b : Number) : (a.minus b).val = a.val - b.val :=
  val_eq (a.rep.sub b.rep)

@[simp] lemma val_times (a b : Number) : (a.times b).val = a.val * b.val :=
  val_eq (a.rep.mul b.rep)

@[simp] lemma val_root (a : Number) : a.root.val = √a.val :=
  val_eq a.rep.radical

def recip (a : Number) (h : 0 < a.val) := a.inverse (a.rep.positive_iff.mpr h)

@[simp] lemma val_recip (a : Number) (h : 0 < a.val) :
    (a.recip h).val = a.val⁻¹ :=
  val_eq (a.rep.reciprocal (a.rep.positive_iff.mpr h))

def quotient (a b : Number) (h : 0 < b.val) := a.times (b.recip h)

@[simp] lemma val_quotient (a b : Number) (h : 0 < b.val) :
    (a.quotient b h).val = a.val / b.val := by simp [quotient,div_eq_mul_inv]

def negate (a : Number) := (known 0).minus a

@[simp] lemma val_negate (a : Number) : a.negate.val = -a.val := by simp [negate]

def half (a : Number) := a.times (known (1/2))

@[simp] lemma val_half (a : Number) : a.half.val = a.val / 2 := by simp [half,div_eq_mul_inv]

def mag (a : Number) : Number :=
  (a.times a).root

@[simp] lemma val_mag (a : Number) : a.mag.val = |a.val| := by
  simp [mag,←pow_two,Real.sqrt_sq_eq_abs]

def bigger (a b : Number) := ((a.plus b).plus (a.minus b).mag).half

@[simp] lemma val_bigger (a b : Number) : (a.bigger b).val = max a.val b.val := by
  simp only [bigger,val_half,val_plus,val_mag,val_minus]
  rcases le_total a.val b.val with h|h
  · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
  ring

end Number

def Value (a : Number) (x : ℝ) := a.val = x

theorem number_model : Models numbers Value where
  literal := Number.val_known
  add := by
    rintro a b _ _ (rfl : a.val = _) (rfl : b.val = _)
    exact Number.val_plus a b
  sub := by
    rintro a b _ _ (rfl : a.val = _) (rfl : b.val = _)
    exact Number.val_minus a b
  mul := by
    rintro a b _ _ (rfl : a.val = _) (rfl : b.val = _)
    exact Number.val_times a b

end ThreeBody.Space.Enclosures
