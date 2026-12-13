module

public import ThreeBody.FallPressure
public import ThreeBody.BrakeOpen

/-! # The energy gap at every ordinary first lineup -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Hill
variable {s : Triple}

def positive (s : Triple) : Prop := 0 < s.1 ∧ 0 < s.2.1 ∧ 0 < s.2.2

def potential (M : Masses) (s : Triple) :=
  M.G*M.m₁*M.m₂/s.1 + M.G*M.m₂*M.m₃/s.2.1 + M.G*M.m₁*M.m₃/s.2.2

def inertia (M : Masses) (s : Triple) :=
  M.m₁*M.m₂/M.total*s.1^2 + M.m₂*M.m₃/M.total*s.2.1^2 + M.m₁*M.m₃/M.total*s.2.2^2

lemma inertia_eq (M : Masses) (Q : Bodies E) : inertia M (distances Q) = M.spread Q := by
  simp only [inertia,distances,leftGap,rightGap,Masses.spread,Masses.relative,real_inner_self_eq_norm_sq]

lemma inertia_pos (M : Masses) (hs : positive s) : 0 < inertia M s := by
  have := M.h₁
  have := M.h₂
  have := M.h₃
  have := M.total_pos
  obtain ⟨_,_,_⟩ := hs
  unfold inertia
  positivity

lemma ordinary_near (hs : positive s) : ∀ᶠ z in 𝓝 s, positive z := by
  exact (continuousAt_fst.eventually (lt_mem_nhds hs.1)).and
    ((continuousAt_snd.fst.eventually (lt_mem_nhds hs.2.1)).and
      (continuousAt_snd.snd.eventually (lt_mem_nhds hs.2.2)))

lemma potential_cont (M : Masses) (hs : positive s) : ContinuousAt (potential M) s := by
  exact ((continuousAt_const.div continuousAt_fst hs.1.ne').add
    (continuousAt_const.div continuousAt_snd.fst hs.2.1.ne')).add
      (continuousAt_const.div continuousAt_snd.snd hs.2.2.ne')

lemma cap_pos (M : Masses) (h : ℝ) (hs : positive s) : 0 < diameterCap M h ‖s‖ := by
  apply diameterCap_pos
  simp only [Prod.norm_def,lt_max_iff]
  exact Or.inl (norm_pos_iff.mpr hs.1.ne')

def gain (M : Masses) (h : ℝ) (s : Triple) :=
  (pullFloor M (diameterCap M h ‖s‖)*minimumTime M h)^2 * inertia M s/2

lemma gain_pos (M : Masses) (hh : 0 < h) (hs : positive s) :
    0 < gain M h s := half_pos (mul_pos (pow_pos (mul_pos (pullFloor_pos M (cap_pos M h hs))
      (minimumTime_pos M hh)) _) (inertia_pos M hs))

lemma gain_cont (M : Masses) (h : ℝ) (hs : positive s) : ContinuousAt (gain M h) s := by
  have hp : ContinuousAt (fun x : Triple => diameterCap M h ‖x‖) s :=
    continuousAt_id.norm.add continuousAt_const
  have hd := continuousAt_const (y := M.G*M.total) |>.div (hp.pow 3) (pow_ne_zero 3 (cap_pos M h hs).ne')
  have hi : Continuous (inertia M) := by unfold inertia;fun_prop
  exact (((hd.mul continuousAt_const).pow 2).mul hi.continuousAt).div_const _

end Hill

end ThreeBody.Release
