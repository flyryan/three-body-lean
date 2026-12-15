module

public import ThreeBody.SpaceFlyoutWaveMajorant

/-! # Distance-graded Laurent polynomials and their norm estimates -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Sparse
variable {s l p b e : ℝ} {x : State} {W : ℝ → State} {N : ℕ} {z w : ℂ}
structure Band where
  order : ℕ
  row : Row
  deriving Inhabited, Repr

namespace Band
noncomputable def val (a : Band) (x : State) := (x.Z:ℂ)^a.order * a.row.val x
def weight (a : Band) (u : Speed) := zMax^a.order * a.row.weight u
def times (a c : Band) : Band := ⟨a.order+c.order,a.row*c.row⟩
def bar (a : Band) : Band := ⟨a.order,a.row.bar⟩
def scale (c : ℚ) (a : Band) : Band := ⟨a.order,Row.scale c a.row⟩
def collect (a : Band) : Band := ⟨a.order,a.row.collect⟩

lemma times_val (hx : 0 < x.S) (a c : Band) :
    (a.times c).val x = a.val x * c.val x := by
  simp only [times,val,pow_add,Row.mul_val hx];ring

lemma bar_val (a : Band) : a.bar.val x = conj (a.val x) := by
  simp only [bar,val,map_mul,map_pow,Complex.conj_ofReal,Row.bar_val]

lemma scale_val (c : ℚ) (a : Band) : (scale c a).val x = c*a.val x := by
  simp only [scale,val,Row.scale_val];ring

lemma collect_val (a : Band) : a.collect.val x = a.val x := by
  simp only [collect,val,Row.collect_val]

lemma major {u : Speed} (h : Region x p b) (hu : u.Allows p) (a : Band) :
    ‖a.val x‖ ≤ (a.weight u:ℝ)*b^a.order := by
  have hz : x.Z ≤ (zMax:ℝ)*b := by rw [zMax];push_cast;exact h.z_le
  rw [val,norm_mul,norm_pow,Complex.norm_of_nonneg h.z_pos.le,weight,Rat.cast_mul,
    Rat.cast_pow,mul_right_comm,←mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ h.z_pos.le hz _) (a.row.major h hu)
    (norm_nonneg _) (pow_nonneg (h.z_pos.le.trans hz) _)

lemma cost_nonneg {u : Speed} (h : Region x p b) (hu : u.Allows p) (a : Band) :
    0 ≤ (a.weight u:ℝ) :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (a.major h hu)) (pow_pos h.b_pos _)

lemma above {u : Speed} (h : Region x p b) (hu : u.Allows p) (a : Band)
    (hn : N ≤ a.order) : ‖a.val x‖ ≤ (a.weight u:ℝ)*b^N :=
  (a.major h hu).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one h.b_pos.le h.b_le hn) (a.cost_nonneg h hu))
end Band

structure Series where
  data : List Band
  deriving Inhabited, Repr

namespace Series
noncomputable def total (x : State) (as : List Band) : ℂ :=
  (as.map (fun a => a.val x)).sum
noncomputable def val (P : Series) (x : State) := total x P.data
def weight (P : Series) (u : Speed) := (P.data.map (·.weight u)).sum

instance : Zero Series := ⟨⟨[]⟩⟩
instance : Add Series := ⟨fun a c => ⟨a.data++c.data⟩⟩
def bar (P : Series) : Series := ⟨P.data.map Band.bar⟩
def scale (c : ℚ) (P : Series) : Series := ⟨P.data.map (Band.scale c)⟩
def term (d : ℕ) (r : Row) : Series := ⟨[⟨d,r⟩]⟩

lemma cons (a : Band) (as : List Band) : total x (a::as) = a.val x + total x as := rfl
lemma append (as cs : List Band) :
    total x (as++cs) = total x as + total x cs := by simp [total]

lemma zero_val : (0 : Series).val x = 0 := rfl
lemma add_val (a c : Series) : (a+c).val x = a.val x + c.val x := append _ _
lemma term_val (d : ℕ) (r : Row) : (term d r).val x = (x.Z:ℂ)^d*r.val x := by
  simp [term,val,total,Band.val]

lemma bar_val (a : Series) : a.bar.val x = conj (a.val x) := by
  rw [bar,val,val]
  dsimp only
  induction a.data with
  | nil => simp [total]
  | cons m ms ih => rw [List.map_cons,cons,Band.bar_val,ih,cons,map_add]

lemma scale_val (c : ℚ) (a : Series) : (scale c a).val x = c*a.val x := by
  rw [scale,val,val]
  dsimp only
  induction a.data with
  | nil => simp [total]
  | cons m ms ih => rw [List.map_cons,cons,Band.scale_val,ih,cons,mul_add]
end Series

end Tidal.Shooting.Wave.Sparse

end ThreeBody.Space
