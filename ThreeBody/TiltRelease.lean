module

public import ThreeBody.TiltSeal

/-! # A normalized release from a triangle in Jacobi coordinates -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Far
open Axis
variable {a b c d e h k u l n j z : ℝ} {ι : Type*} {L : Filter ι}

/-- A choice of unit in which the initial separation of bodies two and three is one. -/
structure ReleaseData (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Masses) where
  T : ℝ
  q : ℝ → Bodies E
  v : ℝ → Bodies E
  first : FirstContact M T q v
  unit : ‖x (q 0)‖ = 1

namespace ReleaseData
variable (D : ReleaseData E M)

def ε := (radius M (D.q 0))⁻¹
def h₀ := M.binding (D.q 0)
def Clear := ∀ t ∈ Icc 0 D.T,
  0 < left (D.q t) ∧ 0 < right (D.q t) ∧ 0 < radius M (D.q t)

lemma start : triangle (D.q 0) := D.first.rank 0 (left_mem_Ico.mpr D.first.time)
lemma small : 0 < D.ε := inv_pos.mpr (radius_pos M D.start)
lemma initial : D.ε * radius M (D.q 0) = 1 := inv_mul_cancel₀ (radius_pos M D.start).ne'

def track : Oblique.Track where
  ε := D.ε
  T := D.T
  a t := ‖x (D.q t)‖
  u := sealedValue D.T (fun t => inward (D.q t) (D.v t))
  H := sealedValue D.T (fun t => impulse M (D.q t) (D.v t))
  C t := cosine M (D.q t)
  S t := sine M (D.q t)
  f t := radialCoeff M D.ε (D.q t)
  g t := torqueCoeff M D.ε (D.q t)
  j t := recoil M (D.q t)

lemma x_cont : ContinuousOn (fun t => x (D.q t)) (Icc 0 D.T) :=
  D.first.continuous.snd.snd.sub D.first.continuous.snd.fst

lemma y_cont : ContinuousOn (fun t => y M (D.q t)) (Icc 0 D.T) :=
  ((D.first.continuous.fst.sub D.first.continuous.snd.fst).const_smul _).sub
    (D.x_cont.const_smul _)

lemma inward_cont :
    ContinuousOn (fun t => inward (D.q t) (D.v t)) (Ico 0 D.T) := by
  have hv := D.first.toContact.segment.velocities
  have hx := D.x_cont.mono Ico_subset_Icc_self
  exact (((hv.snd.snd.sub hv.snd.fst).inner (𝕜 := ℝ) hx).neg).div hx.norm
    fun t ht => (inner_pos (D.first.rank _ ht)).ne'

lemma u_eq (ht : t ∈ Ico 0 D.T) : D.track.u t = inward (D.q t) (D.v t) :=
  seal_eq ht D.inward_cont

lemma H_eq (ht : t ∈ Ico 0 D.T) : D.track.H t = impulse M (D.q t) (D.v t) :=
  seal_eq ht D.first.toContact.segment.continuous.2

lemma directions {s : Set ℝ} (hi : s ⊆ Icc 0 D.T)
    (hn : ∀ t ∈ s, 0 < ‖x (D.q t)‖ ∧ 0 < ‖y M (D.q t)‖) :
    ContinuousOn D.track.C s ∧ ContinuousOn D.track.S s := by
  have hx := D.x_cont.mono hi
  have hy := D.y_cont.mono hi
  have hu := hx.inner (𝕜 := ℝ) hy
  have ha := (((hx.norm.pow 2).mul (hy.norm.pow 2)).sub (hu.pow 2)).sqrt
  have hb := hx.norm.mul hy.norm
  have hd (t : ℝ) (ht : t ∈ s) := (mul_pos (hn t ht).1 (hn t ht).2).ne'
  exact ⟨hu.div hb hd,ha.div hb hd⟩

end ReleaseData

end Far

end ThreeBody.Release
