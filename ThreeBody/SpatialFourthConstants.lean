module

public import ThreeBody.SpatialFourthCone

/-! # When a single collision determines the conserved quantities -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e h ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {l v z : ℝ}


/-- With nonzero slope, either of the two conserved quantities suffices.
The last two alternatives require no independent measurements. With
zero slope, one can instead give both constants. -/
def Guard (M : Masses) (P V : Triple3) (f : ℝ → Triple3) (t e ι : ℝ) : Prop :=
  (e=M.energyOf P V ∧ ι=spinSquare M P V) ∨
    deriv (inertiaAt M f) t≠0 ∧
    (e=M.energyOf P V ∨ ι=spinSquare M P V ∨
      Decisive (inertiaAt M f) t (signature M) (internal M (M.energyOf P V) f t)
        (√(marker M)) (spinSquare M P V) ∨ internal M (M.energyOf P V) f t=0)

lemma Guard.both (hg : Guard M P V f t (N.energyOf Q W) (spinSquare N Q W))
    (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (j : Sight M (M.energyOf P V) D f t d) (k : Sight N (N.energyOf Q W) F g t w)
    (mt : Eight (inertiaAt M f) t (inertiaAt N g) t) :
    N.energyOf Q W=M.energyOf P V ∧ spinSquare N Q W=spinSquare M P V := by
  rcases hg with h|⟨hl,ha⟩
  · exact h
  have hj := j.fingerprint H
  have hk := mt.seven.symm.fingerprint (k.fingerprint K)
  rcases hj.info hk hl with h|⟨_,he,hi,_⟩
  · exact ⟨h.2.1,h.2.2.1⟩
  suffices hz : internal M (M.energyOf P V) f t=0 by
    rw [hz,zero_div,sub_zero] at he
    rw [hz,mul_zero,zero_mul,zero_div,add_zero] at hi
    exact ⟨he,hi⟩
  rcases ha with he'|hi'|hd|hz
  · linarith only [he,he']
  · have h : 0 < inertiaAt M f t := j.law.apart
    exact (mul_eq_zero.mp (show internal M (M.energyOf P V) f t*inertiaAt M f t=0 by
      linarith only [hi,hi'])).resolve_right h.ne'
  · linarith only [he,(hj.resolve hk hl (sq_nonneg _) hd).2.1]
  exact hz

lemma spin_relabel (hr : Cycled M P V f N Q W g) : spinSquare N Q W=spinSquare M P V := by
  rcases hr with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
    simp only [spin_cycle]

open Shooting.Inclined (total angular_vector vector_eq)

lemma spin_scale (h : Scale s M N) (P V : Triple3) :
    spinSquare N (s • P) (s • V)=spinSquare M P V := by
  have he : total N (s • P) (s • V)=total M P V := by
    apply vector_eq
    intro x y
    rw [←angular_vector,←angular_vector]
    have hs := h.pos
    have hm := M.total_pos
    simp only [Masses.angular,Masses.relative,components,Scale.triple,h.one,h.two,h.three,
      h.total,real_inner_smul_left,Real.inner_apply]
    field_simp
  rw [spinSquare,spinSquare,he]

end ThreeBody.Space.Tidal.LongRange.Impact
