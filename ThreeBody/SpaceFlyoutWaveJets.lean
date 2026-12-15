module

public import ThreeBody.SpaceFlyoutWaveTrim

/-! # Finite expansions with a certified geometric weight on the residual -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Sparse
variable {s l p b e : ℝ} {x : State} {W : ℝ → State} {N : ℕ} {z w : ℂ}
structure Config where
  speed : Speed
  order : ℕ
  deriving Inhabited, Repr

/-- The series itself is unconstrained. On the physically allowed states
the error has at least order N+1, even with an empty coefficient list. -/
structure Jet where
  series : Series
  error : ℚ
  deriving Inhabited, Repr

namespace Jet
variable {C : Config} {a d : Jet}

def pure (f : Series) : Jet := ⟨f,0⟩
def cut (a : Jet) : Jet := ⟨a.series.trim,a.error⟩
def scale (q : ℚ) (a : Jet) : Jet := ⟨Series.scale q a.series,|q| * a.error⟩
def bar (a : Jet) : Jet := ⟨a.series.bar,a.error⟩
instance : Zero Jet := ⟨pure 0⟩
instance : Add Jet := ⟨fun a d => ⟨a.series+d.series,a.error+d.error⟩⟩
instance : Neg Jet := ⟨scale (-1)⟩
instance : Sub Jet := ⟨fun a d => a + -d⟩

def Holds (a : Jet) (C : Config) (x : State) (b : ℝ) (z : ℂ) : Prop :=
  ‖z - a.series.val x‖ ≤ (a.error:ℝ)*b^(C.order+1)

lemma pure_val (C : Config) (x : State) (b : ℝ) (f : Series) :
    (pure f).Holds C x b (f.val x) := by
  simp [Holds,pure]

lemma zero_val (C : Config) (x : State) (b : ℝ) : (0 : Jet).Holds C x b 0 :=
  (Series.zero_val (x:=x)) ▸ pure_val C x b 0

namespace Holds
lemma revalue (h : a.Holds C x b z) (he : z=w) : a.Holds C x b w := he ▸ h

lemma cut (h : a.Holds C x b z) : a.cut.Holds C x b z := by
  simpa only [Holds,Jet.cut,Series.trim_val] using h

lemma bar (h : a.Holds C x b z) : a.bar.Holds C x b (conj z) := by
  simpa only [Holds,Jet.bar,Series.bar_val,←map_sub,Complex.norm_conj] using h

lemma scale (h : a.Holds C x b z) (q : ℚ) : (scale q a).Holds C x b (q*z) := by
  rw [Holds,Jet.scale]
  simp only [Series.scale_val,←mul_sub,norm_mul,Complex.norm_ratCast,Rat.cast_mul,
    Rat.cast_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

lemma add (h : a.Holds C x b z) (hd : d.Holds C x b w) :
    (a+d).Holds C x b (z+w) := by
  change ‖z+w-(a.series+d.series).val x‖ ≤ ↑(a.error+d.error : ℚ)*_
  rw [Series.add_val,add_sub_add_comm,Rat.cast_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add h hd)

lemma neg (h : a.Holds C x b z) : (-a).Holds C x b (-z) := by
  exact (h.scale (-1)).revalue (by simp)

lemma sub (h : a.Holds C x b z) (hd : d.Holds C x b w) :
    (a-d).Holds C x b (z-w) := by rw [sub_eq_add_neg];exact h.add hd.neg

lemma positive (h : a.Holds C x b z) (hb : 0 < b) : 0 ≤ (a.error:ℝ) :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) (pow_pos hb _)

lemma error_bound (h : a.Holds C x b z) (hb : 0 < b) (hb' : b ≤ 1) :
    ‖z-a.series.val x‖ ≤ (a.error:ℝ) := by
  apply le_trans h
  exact mul_le_of_le_one_right (h.positive hb) (pow_le_one₀ hb.le hb')

lemma bound (h : a.Holds C x b z) (hx : Region x p b) (hp : C.speed.Allows p) :
    ‖z‖ ≤ ↑(a.series.weight C.speed+a.error : ℚ) := by
  rw [Rat.cast_add,add_comm]
  exact (norm_le_norm_sub_add z (a.series.val x)).trans
    (add_le_add (h.error_bound hx.b_pos hx.b_le) (a.series.quick hx hp))

end Holds
end Jet

end Tidal.Shooting.Wave.Sparse

end ThreeBody.Space
