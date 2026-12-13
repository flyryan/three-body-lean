module

public import ThreeBody.SpatialBoundary

/-! # Recovering the inertial frame for any position and velocity of the center of mass -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

abbrev Triple3 := Bodies E

def diag (x : E) : Triple3 := (x,x,x)

def shiftBy (x : E) (q : Triple3) := q + diag x

lemma shift_center (M : Masses) (x : E) (q : Triple3) :
    M.center (shiftBy x q) = M.center q + x := by
  have h := center_sub_diag M (shiftBy x q) x
  rw [show shiftBy x q - (x,x,x) = q by exact add_sub_cancel_right q (diag x)] at h
  exact (sub_eq_iff_eq_add.mp h.symm)

lemma restore (M : Masses) (q : Triple3) : shiftBy (M.center q) (centered M q) = q :=
  sub_add_cancel q (diag (M.center q))

lemma shift_ordinary (x : E) (q : Triple3) :
    Sundman.ordinary (shiftBy x q) ↔ Sundman.ordinary q := by
  simp only [Sundman.ordinary,leftGap,rightGap,shiftBy,diag,Prod.fst_add,Prod.snd_add,
    add_sub_add_right_eq_sub]

lemma shift_accel (M : Masses) (x : E) (q : Triple3) :
    M.accel (shiftBy x q) = M.accel q := by
  simp only [Masses.accel,shiftBy,diag,Prod.fst_add,Prod.snd_add,add_sub_add_right_eq_sub]

lemma shift_spread (M : Masses) (x : E) (q : Triple3) :
    M.spread (shiftBy x q) = M.spread q := by
  simp only [Masses.spread,Masses.relative,shiftBy,diag,Prod.fst_add,Prod.snd_add,
    add_sub_add_right_eq_sub]

lemma shift_energy (M : Masses) (x y : E) (q v : Triple3) :
    M.energyOf (shiftBy x q) (shiftBy y v) = M.energyOf q v := by
  simp only [Masses.energyOf,Masses.binding,shiftBy,diag,Prod.fst_add,Prod.snd_add,
    add_sub_add_right_eq_sub,Masses.spread,Masses.relative]

lemma shift_angular (M : Masses) (x y : E) (q v : Triple3) (u w : E) :
    M.angular (shiftBy x q) (shiftBy y v) u w = M.angular q v u w := by
  simp only [Masses.angular,components,Masses.relative,shiftBy,diag,Prod.fst_add,Prod.snd_add,
    inner_add_left,add_sub_add_right_eq_sub]

lemma centered_angular (M : Masses) (X V : Triple3) (u w : E) :
    M.angular (centered M X) (centered M V) u w = M.angular X V u w := by
  have h := shift_angular M (M.center X) (M.center V) (centered M X) (centered M V) u w
  rw [restore,restore] at h
  exact h.symm

def path (M : Masses) (e : ℝ) (z : ℝ → Phase) (a b : E) (t : ℝ) :=
  shiftBy (a + t • b) (orbit M e z t)

def velocity (M : Masses) (e : ℝ) (z : ℝ → Phase) (b : E) (t : ℝ) :=
  shiftBy b (speed M e z t)

lemma line_deriv (a b : E) (t : ℝ) :
    HasDerivAt (fun u => diag (a + u • b)) (diag b) t := by
  have h := ((hasDerivAt_id' t).smul_const b).const_add a
  rw [one_smul] at h
  exact h.prodMk (h.prodMk h)

namespace Run
variable (H : Run M e z)
include H

lemma path_cont (a b : E) (ht : t ∈ lifetime M e z) : ContinuousAt (path M e z a b) t :=
  (H.orbit_cont ht).add (line_deriv a b t).continuousAt

theorem newton {a b : E} (ht : t ∈ lifetime M e z)
    (hc : Sundman.ordinary (path M e z a b t)) :
    HasDerivAt (path M e z a b) (velocity M e z b t) t ∧
    HasDerivAt (velocity M e z b) (M.accel (path M e z a b t)) t := by
  rw [path,shift_ordinary] at hc
  rw [show M.accel (path M e z a b t) = M.accel (orbit M e z t) from shift_accel _ _ _]
  exact ⟨(H.acts ht hc).1.add (line_deriv _ _ _),(H.acts ht hc).2.add_const _⟩

theorem path_center (a b : E) (ht : t ∈ lifetime M e z) :
    M.center (path M e z a b t) = a + t • b := by
  rw [path,shift_center,inside ht,place,(H.valid _).center,zero_add]

end Run

end ThreeBody.Space
