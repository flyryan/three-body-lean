module

public import ThreeBody.TiltLinear
public import ThreeBody.TiltProjection

/-! # Differentiating the inverse-cube divided difference at the far-field scale -/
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

namespace Expansion
variable {ε f g r A C : ι → ℝ}

lemma kernel_first (hf : Expansion L ε f 1 a) (hg : Expansion L ε g 1 b) :
    Expansion L ε (fun i => kernel (f i) (g i)) (3/2) (-(15/4)*(a+b)) := by
  have hn := (hf.sq.add (hf.mul hg)).add hg.sq
  have hd := ((hf.add hg).mul hf.cube).mul hg.cube
  have hh := hn.div hd (by norm_num)
  convert! hh using 1 <;> ring

lemma second_weight (hf : Expansion L ε f 1 a) (hg : Expansion L ε g 1 b)
    (hr : Expansion L ε r 1 0) (M : Masses) :
    Expansion L ε (fun i => gPart M (f i) (g i) (r i) * (2 * r i))
      (3*distant M) (-(15/2)*distant M*(a+b)) := by
  have hh := (((const (distant M)).mul hr).mul (kernel_first hf hg)).mul ((const 2).mul hr)
  convert! hh using 1 <;> ring

lemma gravity (M : Masses) (hp : ∀ i, 0 < ε i)
    (hf : Expansion L ε f 1 (shareL M*a*c)) (hg : Expansion L ε g 1 (shareR M*a*c))
    (hr : Expansion L ε r 1 0) (ha : Tendsto A L (𝓝 a)) (hc : Tendsto C L (𝓝 c)) :
    Tendsto (fun i => (gPart M (f i) (g i) (r i) *
        (2*r i*C i + asymmetry M * (ε i*A i)) - 3*distant M*C i -
        3*distant M*asymmetry M/2 * (1-5*C i^2) * A i * ε i) / ε i) L (𝓝 0) := by
  have h₁ := ((second_weight hf hg hr M).coefficient.mul hc)
  have h₂ := ((((hr.value.const_mul (distant M)).mul (kernel_first hf hg).value).mul_const
    (asymmetry M)).mul ha)
  have h₃ := (((hc.pow 2).const_mul 5).const_sub 1).const_mul (3*distant M*asymmetry M/2)
  have hh := (h₁.add h₂).sub (h₃.mul ha)
  rw [show -(15/2)*distant M*(shareL M*a*c+shareR M*a*c)*c +
    distant M*1*(3/2)*asymmetry M*a - 3*distant M*asymmetry M/2 * (1-5*c^2)*a = 0 by
    rw [← shares]; ring] at hh
  apply hh.congr
  intro i
  have := hp i
  unfold gPart
  field_simp
  ring

end Expansion

end Far

end ThreeBody.Release
