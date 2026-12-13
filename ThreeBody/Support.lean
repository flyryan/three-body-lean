module

public import ThreeBody.BrakeClock

/-! # A comparison form that remains meaningful on a collinear fall -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Brake
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S t r : ℝ} {P Q : Path E} {R B : ℝ → Form}

/-- Keep the comparison form as extra data. Recovering it by inverting the
Gram matrix of the two position columns would fail for a flat release.
Here the physical motion is regular through the terminal time, but the
form can have a pole there. -/
structure Support (D : Euler ι) (T : ℝ) (P : Path E) (R : ℝ → Form) : Prop where
  time : 0 < T
  flow : ∀ t ∈ Icc 0 T, Dynamics D 0 1 P t
  regular : ∀ t ∈ Icc 0 T, D.Regular (P.x t) (P.y t)
  jet : ∀ t ∈ Ico 0 T, Form.Jet R (D.force (P.x t) (P.y t)) t
  radial_form : ∀ t ∈ Ico 0 T, (R t).Q (P.x t) (P.y t) = P.radial t
  nonpos : ∀ t ∈ Ico 0 T, ∀ x y : E, (R t).Q x y ≤ 0
  lower : ∀ t ∈ Ico 0 T, ∀ x y : E, -(‖x‖^2 + ‖y‖^2)/(T-t) ≤ (R t).Q x y

namespace Support
variable (H : Support D T P R)
include H

lemma start : (0:ℝ) ∈ Ico 0 T := left_mem_Ico.mpr H.time

theorem cut (hr : 0 ≤ r) (hs : 0 < S) (he : r+S = T) :
    Support D S (later P r) (fun t => R (r+t)) := by
  have hi (t : ℝ) (ht : t ∈ Icc 0 S) : r+t ∈ Icc 0 T :=
    ⟨add_nonneg hr ht.1,(add_le_add_right ht.2 r).trans_eq he⟩
  have hj (t : ℝ) (ht : t ∈ Ico 0 S) : r+t ∈ Ico 0 T :=
    ⟨add_nonneg hr ht.1,(add_lt_add_right ht.2 r).trans_eq he⟩
  refine ⟨hs,?_,fun u hu => H.regular _ (hi u hu),?_,
    fun u hu => H.radial_form _ (hj u hu),fun u hu => H.nonpos _ (hj u hu),?_⟩
  · intro u hu
    have hh := H.flow _ (hi u hu)
    exact ⟨hh.safe,advance hh.dx,advance hh.dy,advance hh.dv,advance hh.dw⟩
  · intro u hu
    have hh := H.jet _ (hj u hu)
    exact ⟨advance hh.da,advance hh.db,advance hh.dc⟩
  intro u hu x y
  have h := H.lower _ (hj u hu) x y
  rwa [show T-(r+u) = S-u by linarith] at h

lemma energy (ht : t ∈ Icc 0 T) : P.h D t = P.h D 0 := by
  have h (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt (P.h D) 0 s := by
    have he := ((H.flow s hs).energy).div_const 2
    simp only [one_mul,Euler.soft_zero,zero_div] at he
    apply he.congr_of_eventuallyEq
    exact Eventually.of_forall fun r => by unfold Path.h; ring
  exact constant_of_has_deriv_right_zero (f := P.h D) (a := 0) (b := T)
    (fun a ha => (h a ha).continuousAt.continuousWithinAt)
    (fun a ha => (h a (Ico_subset_Icc_self ha)).hasDerivWithinAt) t ht

lemma radial_deriv (ht : t ∈ Icc 0 T) :
    HasDerivAt P.radial (P.energy2 t-D.V (P.x t) (P.y t)) t := by
  convert! (H.flow t ht).radial using 1
  rw [Dynamics.rate,Euler.matrix_zero,D.force_self (H.regular _ ht)]

end Support

end ThreeBody.Brake
