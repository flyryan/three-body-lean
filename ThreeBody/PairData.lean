module

public import ThreeBody.PairMotion
public import ThreeBody.PowerLimit

/-! # The rescaled start energy and uniform bounds for families of limiting records -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.EndGap
open ThreeBody.Uniform Cut
variable {M : Masses} {x y a b c h r p v k T S t u d q n : ℝ} {P : Cut.Track} {Y Z : ℝ → ℝ}

/-- A flat record with positive final gaps, rescaled to unit left gap. -/
structure Sample (M : Masses) where
  h : ℝ
  T : ℝ
  P : Cut.Track
  Y : ℝ → ℝ
  Z : ℝ → ℝ
  fall : EndFall M h T P
  response : Response M P T Y Z
  bound : T ≤ timeBound M h
  extent : P.r 0 - P.r T ≤ Edge.reach M h

def binding (M : Masses) := M.G * M.m₁ * M.m₂

lemma binding_pos (M : Masses) : 0 < binding M := mul_pos (mul_pos M.grav M.h₁) M.h₂

def startField (M : Masses) (x : ℝ) :=
  M.G * (M.m₁*M.m₂ + M.m₂*M.m₃*x/(1-x) + M.m₁*M.m₃*x)

def sideField (M : Masses) (x : ℝ) :=
  M.G * (-(M.m₁+M.m₂*(1-x))+(M.m₃+M.m₂*x)*x^2/(1-x)^2+
    (M.m₁*x-M.m₃*(1-x))*x^2)

lemma side_eq (M : Masses) (hx : x ∈ Ioo (0:ℝ) 1) :
    sideField M x = W M x * x^2 := by
  have := hx.1
  have := sub_pos.mpr hx.2
  unfold sideField W
  field_simp
  ring

lemma side_cont (M : Masses) : ContinuousAt (sideField M) 0 := by
  unfold sideField
  fun_prop (disch := norm_num)

lemma start_cont (M : Masses) : ContinuousAt (startField M) 0 := by
  unfold startField
  fun_prop (disch := norm_num)

lemma time_cont (M : Masses) (hh : 0 < h) : ContinuousAt (timeBound M) h := by
  unfold timeBound
  fun_prop (disch := positivity)

lemma reach_cont (M : Masses) (hh : 0 < h) : ContinuousAt (Edge.reach M) h := by
  unfold Edge.reach lengthCost
  have := time_cont M hh
  have := least_pos M
  fun_prop (disch := positivity)

namespace Sample
variable (D : Sample M)

def ε := D.P.x 0
def motion := pair M D.P D.T D.Y D.Z
def endGap := gap D.P D.T
def endSpan := D.P.r D.T
def ratio := D.P.x D.T

lemma pos : 0 < D.ε := D.fall.small

lemma start : D.h = startField M D.ε := by
  have H := D.fall
  have hi := H.conserved _ H.start
  rw [H.rest,H.still,show kinetic M (D.P.x 0) 0 0 = 0 by simp [kinetic]] at hi
  have ha := (mul_pos (by norm_num : (0:ℝ)<2) M.total_pos).ne'
  have he := (sub_eq_zero.mp ((mul_eq_zero.mp hi.symm).resolve_left ha)).symm
  have hp := H.small
  have hx := sub_pos.mpr (H.inside _ H.start).2
  calc
    _ = D.h * D.P.r 0 * D.P.x 0 := by rw [mul_assoc,H.unit,mul_one]
    _ = _ := by rw [he];unfold V startField ε;field_simp

lemma span_high (ht : t ∈ Icc 0 D.T) : normalized D.P t ≤ 1 := by
  have h := D.fall.shrinking D.fall.start ht ht.1
  exact (mul_le_mul_of_nonneg_left h D.pos.le).trans D.fall.span_start.le

lemma span_low (ht : t ∈ Icc 0 D.T) : 1 - D.ε * Edge.reach M D.h ≤ normalized D.P t := by
  have h := D.fall.shrinking ht D.fall.finish ht.2
  have hx : D.P.r 0 - D.P.r t ≤ Edge.reach M D.h :=
    (sub_le_sub_left h _).trans D.extent
  rw [← D.fall.span_start]
  unfold normalized ε
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_comm.mp hx) D.pos.le

end Sample

end ThreeBody.Release.EndGap
