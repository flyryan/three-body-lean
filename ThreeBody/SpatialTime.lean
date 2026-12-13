module

public import ThreeBody.SpatialTotal

/-! # Changing the time origin and reversing a lifted motion -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

def rewind (z : ℝ → Phase) (t : ℝ) := rev (z (-t))

lemma rewind_twice (z : ℝ → Phase) : rewind (rewind z) = z := by
  funext s
  rw [rewind,rewind,neg_neg,rev_rev]

lemma clock_rewind (M : Masses) (e : ℝ) (z : ℝ → Phase) (t : ℝ) :
    clock M e (rewind z) t = -clock M e z (-t) := by
  simp only [clock,rewind,tick_rev]
  rw [intervalIntegral.integral_comp_neg (fun s => tick M e (z s)),neg_zero,
    intervalIntegral.integral_symm]

lemma lifetime_rewind (M : Masses) (e : ℝ) (z : ℝ → Phase) (t : ℝ) :
    t ∈ lifetime M e (rewind z) ↔ -t ∈ lifetime M e z := by
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨-s,by rw [clock_rewind,neg_neg]⟩
  rintro ⟨s,hs⟩
  exact ⟨-s,by rw [clock_rewind,neg_neg,hs,neg_neg]⟩

lemma lower_bound (M : Masses) (e : ℝ) (z : ℝ → Phase) :
    BddBelow (lifetime M e z) ↔ BddAbove (lifetime M e (rewind z)) := by
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨-b,fun t ht => le_neg.mpr (hb ((lifetime_rewind _ _ _ t).mp ht))⟩
  rintro ⟨b,hb⟩
  exact ⟨-b,fun t ht => neg_le.mpr (hb
    ((lifetime_rewind _ _ _ _).mpr (by rw [neg_neg]; exact ht)))⟩

lemma rewind_clear (hc : Clear z 0) : Clear (rewind z) 0 := by
  rw [Clear,rewind,neg_zero,vol_rev]
  exact hc

namespace Run
variable (H : Run M e z)
include H

lemma past : Run M e (rewind z) := by
  refine ⟨fun t => ⟨(H.full (-t)).1,?_⟩,fun t => (H.valid (-t)).rev⟩
  have hd := rev.hasFDerivAt.comp_hasDerivAt t (H.full.reverse t)
  rw [along,neg_one_smul,map_neg,←flow_rev] at hd
  exact hd

lemma backward (ht : t ∈ lifetime M e (rewind z)) :
    inverse M e (rewind z) t = -inverse M e z (-t) := by
  apply H.past.increasing.injective
  rw [H.past.forth ht,clock_rewind,neg_neg,H.forth ((lifetime_rewind _ _ _ _).mp ht),neg_neg]

lemma past_positions (t : ℝ) : orbit M e (rewind z) t = orbit M e z (-t) := by
  by_cases ht : t ∈ lifetime M e (rewind z)
  · rw [inside ht,inside ((lifetime_rewind _ _ _ _).mp ht),place,place,H.backward ht,
      rewind,neg_neg,pos_rev]
  rw [orbit,ite_eq_right ht,orbit,ite_eq_right (mt (lifetime_rewind M e z t).mpr ht)]

lemma past_speeds (ht : t ∈ lifetime M e (rewind z)) :
    speed M e (rewind z) t = -speed M e z (-t) := by
  rw [speed,speed,H.backward ht,rewind,neg_neg,vel_rev]

lemma shift (s : ℝ) : Run M e (fun t => z (s+t)) :=
  ⟨fun t => ⟨(H.full _).1,(H.full (s+t)).2.comp_const_add s t⟩,fun _ => H.valid _⟩

lemma elapsed (s t : ℝ) :
    clock M e (fun u => z (s+u)) t = clock M e z (s+t) - clock M e z s := by
  apply sub_eq_zero.mp
  apply frozen (f := fun t => clock M e (fun u => z (s+u)) t -
    (clock M e z (s+t) - clock M e z s)) _ _ t
  · intro u
    have hd := ((H.shift s).clock_deriv u).sub
      (((H.clock_deriv (s+u)).comp_const_add s u).sub_const (clock M e z s))
    rw [sub_self] at hd
    exact hd
  simp only [clock_zero,add_zero,sub_self]

lemma translated_upper (hb : BddAbove (lifetime M e z)) (s : ℝ) :
    BddAbove (lifetime M e (fun t => z (s+t))) := by
  refine ⟨tip M e z - clock M e z s,?_⟩
  rintro _ ⟨u,rfl⟩
  rw [H.elapsed]
  exact by linarith only [H.below_tip hb (s+u)]

end Run

end ThreeBody.Space
