module

public import ThreeBody.FlightCompare

/-! # A falling arc with an unrestricted terminal configuration -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Brake
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S t r : ℝ} {P Q : Path E}

/-- The kinetic and potential energies need not be finite at the end.
A rest start makes the last field automatic. Starting later on such a
fall gives a second arc whose initial tensor is still nonpositive. -/
structure Arc (D : Euler ι) (T : ℝ) (P : Path E) : Prop where
  time : 0 < T
  xc : ContinuousOn P.x (Icc 0 T)
  yc : ContinuousOn P.y (Icc 0 T)
  flow : ∀ t ∈ Ico 0 T, Dynamics D 0 1 P t
  rank : ∀ t ∈ Ico 0 T, 0 < P.detGram t
  still : ∀ t ∈ Ico 0 T, ∀ u z, spin P u z t = 0
  initial : ∀ x y : E, (P.tensor 0).Q x y ≤ 0

def Rest (P : Path E) := P.v 0 = 0 ∧ P.w 0 = 0

lemma Rest.zero (hp : Rest P) (x y : E) : (P.tensor 0).Q x y = 0 := by
  simp [Path.tensor,Form.Q,hp.1,hp.2]

lemma Rest.radial (hp : Rest P) : P.radial 0 = 0 := by simp [Path.radial,hp.1,hp.2]

lemma Rest.binding (hp : Rest P) (D : Euler ι) : P.h D 0 = -D.V (P.x 0) (P.y 0) := by
  simp [Path.h,Path.energy2,hp.1,hp.2]

lemma tensor_continuous {p : Path E} (h : Dynamics D 0 1 p t)
    (hf : 0 < p.detGram t) {u w : ℝ → E}
    (hu : ContinuousAt u t) (hw : ContinuousAt w t) :
    ContinuousAt (fun s => (p.tensor s).Q (u s) (w s)) t := by
  have hx := h.dx.continuousAt
  have hy := h.dy.continuousAt
  have hv := h.dv.continuousAt
  have hz := h.dw.continuousAt
  have hi : ContinuousAt (fun s => (p.detGram s)⁻¹) t :=
    (((hx.norm.pow 2).mul (hy.norm.pow 2)).sub ((hx.inner (𝕜 := ℝ) hy).pow 2)).inv₀ hf.ne'
  have hl : ContinuousAt p.left t :=
    hi.smul (((hy.norm.pow 2).smul hx).sub ((hx.inner (𝕜 := ℝ) hy).smul hy))
  have hr : ContinuousAt p.right t :=
    hi.smul (((hx.norm.pow 2).smul hy).sub ((hx.inner (𝕜 := ℝ) hy).smul hx))
  exact (((hv.inner (𝕜 := ℝ) hl).mul (hu.norm.pow 2)).add
    (((hz.inner (𝕜 := ℝ) hl).const_mul 2).mul (hu.inner (𝕜 := ℝ) hw))).add
    ((hz.inner (𝕜 := ℝ) hr).mul (hw.norm.pow 2))

namespace Arc
variable (H : Arc D T P)
include H

lemma start : (0:ℝ) ∈ Ico 0 T := left_mem_Ico.mpr H.time

lemma fan : Fan D 0 1 T P :=
  ⟨one_pos,fun _ h => H.flow _ (Ioo_subset_Ico_self h),
    fun _ h => H.rank _ (Ioo_subset_Ico_self h),fun _ h => H.still _ (Ioo_subset_Ico_self h)⟩

lemma regular (ht : t ∈ Ico 0 T) : D.Regular (P.x t) (P.y t) := regular_rank (H.rank t ht)

lemma radial_form (ht : t ∈ Ico 0 T) : (P.tensor t).Q (P.x t) (P.y t) = P.radial t := by
  obtain ⟨hx,hy⟩ := P.representation (H.rank t ht) (H.still t ht)
  rw [Path.radial,hx,hy,Form.eval_inner]

lemma hr (ht : t ∈ Ico 0 T) : P.h D t = P.h D 0 := by
  have h (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt (P.h D) 0 s := by
    have he := ((H.flow s ⟨hs.1,hs.2.trans_lt ht.2⟩).energy).div_const 2
    simp only [one_mul,Euler.soft_zero,zero_div] at he
    apply he.congr_of_eventuallyEq
    exact Eventually.of_forall fun r => by unfold Path.h;ring
  exact constant_of_has_deriv_right_zero (f := P.h D) (a := 0) (b := t)
    (fun a ha => (h a ha).continuousAt.continuousWithinAt)
    (fun a ha => (h a (Ico_subset_Icc_self ha)).hasDerivWithinAt) t (right_mem_Icc.mpr ht.1)

lemma speed (ht : t ∈ Ico 0 T) :
    P.energy2 t = 2*(D.V (P.x t) (P.y t) + P.h D 0) := by
  have h := H.hr ht
  unfold Path.h at h ⊢
  linarith only [h]

lemma radial_deriv (ht : t ∈ Ico 0 T) :
    HasDerivAt P.radial (D.V (P.x t) (P.y t)+2*P.h D 0) t := by
  convert! (H.flow t ht).radial using 1
  rw [Dynamics.rate,Euler.matrix_zero,D.force_self (H.regular ht),H.speed ht]
  ring

lemma spent_deriv (ht : t ∈ Ico 0 T) :
    HasDerivAt (P.spent D 0) (P.energy2 t/2) t := by
  convert! (H.radial_deriv ht).sub ((hasDerivAt_id' t).const_mul (P.h D 0)) using 1
  rw [H.speed ht]
  ring

end Arc

end ThreeBody.Brake
