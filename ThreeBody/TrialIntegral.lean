module

public import ThreeBody.TrialCurve

/-! # A quadratic lower bound from a parabolic test -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Brake
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S t r : ℝ} {P Q : Path E}

variable {k l d h : ℝ}

theorem Arc.test_curve (H : Arc D T P) (hp : Rest P) (he : P.h D 0 = -h)
    (ht : t ∈ Ioo 0 T) (x y : ℝ → E) (hx : Continuous x) (hy : Continuous y)
    (hx' : x t = P.x t) (hy' : y t = P.y t)
    (hc : ∀ s ∈ Ioo 0 t, ∃ v w, HasDerivAt x v s ∧ HasDerivAt y w s ∧
      ‖v‖^2+‖w‖^2 ≤ d*s^2)
    (hf : ∀ s ∈ Ioo 0 t, k+l*(t^2-s^2) ≤ (D.force (P.x s) (P.y s)).Q (x s) (y s)) :
    3*k+(2*l-d)*t^2 ≤ 3*h := by
  let f := fun s => (P.radial s - (P.tensor s).Q (x s) (y s)) + trialPrimitive t k l d h s
  have hsub : Icc 0 t ⊆ Ico 0 T := fun _ s => ⟨s.1,s.2.trans_lt ht.2⟩
  have hm : MonotoneOn f (Icc 0 t) := by
    have h₁ (s : ℝ) (hs : s ∈ Ioo 0 t) : ∃ a, HasDerivAt f a s ∧ 0 ≤ a := by
      obtain ⟨v,w,hv,hw,hs'⟩ := hc s hs
      obtain ⟨a,ha,hl⟩ := H.test_deriv ⟨hs.1,hs.2.trans ht.2⟩ hv hw he hs' (hf s hs)
      exact ⟨_,ha.add (trialPrimitive_deriv t k l d h s),by linarith only [hl]⟩
    choose! g hg using h₁
    refine mono_closed ?_ (fun s hs => (hg s hs).1) (fun s hs => (hg s hs).2)
    intro u hu
    have hs := hsub hu
    exact ((((H.radial_deriv hs).continuousAt.sub
      (tensor_continuous (H.flow u hs) (H.rank u hs) hx.continuousAt hy.continuousAt))).add
      (trialPrimitive_deriv t k l d h u).continuousAt).continuousWithinAt
  have ha := hm (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le) ht.1.le
  have h₀ : trialPrimitive t k l d h 0 = 0 := by simp [trialPrimitive]
  simp only [f,hp.radial,hp.zero,h₀,hx',hy',H.radial_form (Ioo_subset_Ico_self ht),
    sub_self,zero_add] at ha
  exact trialPrimitive_final ht.1 ha

def bow (t a : ℝ) (x y : E) (s : ℝ) := x + (a*(t^2-s^2)) • y

lemma bow_deriv (t a : ℝ) (x y : E) (s : ℝ) :
    HasDerivAt (bow t a x y) ((-2*a*s) • y) s := by
  have hh := ((((hasDerivAt_id' s).pow 2).const_sub (t^2)).const_mul a).smul_const y
  convert! hh.const_add x using 1
  simp only [Nat.cast_ofNat]
  module

end ThreeBody.Brake
