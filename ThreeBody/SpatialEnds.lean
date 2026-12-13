module

public import ThreeBody.SpatialExtension

/-! # Finite endpoints mean total collision, in either time direction -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

def Arrival (f : ℝ → Triple3) (D : Set ℝ) (x y : E) : Prop :=
  (BddAbove D → Tendsto f (𝓝[<] (sSup D)) (𝓝 (diag (x + sSup D • y)))) ∧
  (BddBelow D → Tendsto f (𝓝[>] (sInf D)) (𝓝 (diag (x + sInf D • y))))

def LocallyFinite (f : ℝ → Triple3) (D : Set ℝ) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, {t ∈ Icc a b | ¬ Sundman.ordinary (f t)}.Finite

namespace Run
variable (H : Run M e z)
include H

theorem path_finite (x y : E) :
    LocallyFinite (path M e z x y) (lifetime M e z) := by
  intro a ha b hb
  simpa only [path,shift_ordinary] using H.finite_contacts ha hb

lemma see_endpoint (x y : E) (ht : t ∉ lifetime M e z) (D : Set ℝ) :
    Tendsto (path M e z x y) (𝓝[D] t) (𝓝 (diag (x + t • y))) := by
  have h : ContinuousAt (path M e z x y) t :=
    H.all_cont.continuousAt.add (line_deriv x y t).continuousAt
  have he : path M e z x y t = diag (x + t • y) := by
    rw [path,shiftBy,orbit,ite_eq_right ht,zero_add]
  rw [←he]
  exact h.continuousWithinAt

lemma below (hb : BddBelow (lifetime M e z)) :
    sInf (lifetime M e z) ∉ lifetime M e z := by
  rintro ⟨s,hs⟩
  have ht := H.increasing (sub_one_lt s)
  exact ht.not_ge (hs.symm ▸ (csInf_le hb (show clock M e z (s-1) ∈ lifetime M e z from
    ⟨_,rfl⟩)))

theorem arrival (x y : E) :
    Arrival (path M e z x y) (lifetime M e z) x y :=
  ⟨fun hb => H.see_endpoint x y (H.end_outside hb) _,
    fun hb => H.see_endpoint x y (H.below hb) _⟩

end Run

def solution (M : Masses) (Q V : Triple3) (z : ℝ → Phase) :=
  path M (M.energyOf Q V) z (M.center Q) (M.center V)

namespace Start
variable (H : Start M Q V z)
include H

lemma initial : solution M Q V z 0 = Q := by
  rw [solution,path,zero_smul,add_zero,H.motion.starts.1,H.positions,restore]

lemma initial_rate (h : Sundman.ordinary Q) : HasDerivAt (solution M Q V z) V 0 := by
  have hc : Sundman.ordinary (solution M Q V z 0) := by rwa [H.initial]
  have hd := (H.motion.newton (at_zero _ _ _) hc).1
  rw [velocity,H.motion.starts.2,H.velocities,restore] at hd
  exact hd

theorem forever (h : M.angular Q V x y ≠ 0) : lifetime M (M.energyOf Q V) z = univ := by
  apply H.motion.all_times (s := 0) (x := x) (y := y)
  rw [←(H.motion.valid 0).angular_eq H.regular,H.positions,H.velocities,centered_angular]
  exact h

end Start

end ThreeBody.Space
