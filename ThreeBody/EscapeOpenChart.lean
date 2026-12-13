module

public import ThreeBody.EscapeOpenRoot

/-! # Continuity and recovery on the positive real square-root branch -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {M : Masses} {E ε a b k d r : ℝ} {p z : Lift.Phase}

namespace Projection
open Lift
variable {P : Start} {x u y v : ℂ}

def takeX (a : ℝ) (Q : Bodies ℂ) := a⁻¹ • leftGap Q
def takeY (a : ℝ) (Q : Bodies ℂ) := a⁻¹ • outerGap Q

def decode (a b : ℝ) (P : Start) : Lift.Phase :=
  phase (takeX a P.1) (takeX b P.2) (takeY a P.1) (takeY b P.2)
def point (a b : ℝ) (p : Lift.Phase) : Start :=
  (assemble a (Lift.base p) (outer p),assemble b (velocity p) (Lift.speed p))

lemma takeX_eq (ha : 0 < a) (x y : ℂ) : takeX a (assemble a x y) = x := by
  rw [takeX,leftGap,base_eq,inv_smul_smul₀ ha.ne']

lemma takeY_eq (ha : 0 < a) (x y : ℂ) : takeY a (assemble a x y) = y := by
  rw [takeY,outer_eq,inv_smul_smul₀ ha.ne']

lemma chart (hr : 0 < (root p).re) (hf : defect p = 1) :
    phase (Lift.base p) (velocity p) (outer p) (Lift.speed p) = p := by
  have hu : root p ≠ 0 := fun he => hr.ne' (by rw [he]; rfl)
  have hv : conj (root p) ≠ 0 := by simpa using hu
  have hs : branch (Lift.base p) = root p := branch_square hr
  have hw : tangent (Lift.base p) (velocity p) = Lift.rate p := by
    rw [tangent,hs,velocity]
    field_simp
  have he : (‖Lift.rate p‖^2 - 1)/‖root p‖^2 = innerEnergy p := by
    rw [div_eq_iff (pow_ne_zero _ (norm_ne_zero_iff.mpr hu))]
    unfold defect length at hf
    linarith only [hf]
  rw [phase,hw,hs,he]
  rfl

lemma seed_half (ha : 0 < a) (b : ℝ) (hr : 0 < (root p).re) :
    0 < half (takeX a (point a b p).1) := by
  change 0 < half (takeX a (assemble a (Lift.base p) (outer p)))
  rw [takeX_eq ha,Lift.base,half_square]
  exact sq_pos_of_pos hr

lemma roundtrip (ha : 0 < a) (hb : 0 < b) (hr : 0 < (root p).re) (hf : defect p = 1) :
    decode a b (point a b p) = p := by
  simp only [decode,point,takeX_eq ha,takeX_eq hb,takeY_eq ha,takeY_eq hb]
  exact chart hr hf

lemma takeX_cont (a : ℝ) : Continuous (takeX a) := by unfold takeX leftGap; fun_prop
lemma takeY_cont (a : ℝ) : Continuous (takeY a) := by unfold takeY outerGap; fun_prop

lemma decode_cont (b : ℝ) (hx : 0 < half (takeX a P.1)) :
    ContinuousAt (decode a b) P := by
  have h₁ : ContinuousAt (fun Q : Start => takeX a Q.1) P :=
    ((takeX_cont a).comp continuous_fst).continuousAt
  have h₂ : ContinuousAt (fun Q : Start => takeX b Q.2) P :=
    ((takeX_cont b).comp continuous_snd).continuousAt
  have h₃ : ContinuousAt (fun Q : Start => takeY a Q.1) P :=
    ((takeY_cont a).comp continuous_fst).continuousAt
  have h₄ : ContinuousAt (fun Q : Start => takeY b Q.2) P :=
    ((takeY_cont b).comp continuous_snd).continuousAt
  have hs : ContinuousAt (fun Q : Start => branch (takeX a Q.1)) P := by
    exact ContinuousAt.comp (f := fun Q : Start => takeX a Q.1) (branch_cont hx) h₁
  have ht : ContinuousAt (fun Q : Start => tangent (takeX a Q.1) (takeX b Q.2)) P := by
    unfold tangent
    fun_prop
  exact hs.prodMk (ht.prodMk (h₃.prodMk (h₄.prodMk
    (((ht.norm.pow 2).sub continuousAt_const).div (hs.norm.pow 2)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (branch_ne hx)))))))

lemma decode_near (ha : 0 < a) (hb : 0 < b) (hr : 0 < (root p).re) (hf : defect p = 1) :
    Tendsto (decode a b) (𝓝 (point a b p)) (𝓝 p) ∧
      ∀ᶠ P in 𝓝 (point a b p), 0 < half (takeX a P.1) := by
  have hx := seed_half ha b hr
  have hc := decode_cont b hx
  rw [ContinuousAt,roundtrip ha hb hr hf] at hc
  have hh : Continuous (fun P : Start => half (takeX a P.1)) :=
    half_cont.comp ((takeX_cont a).comp continuous_fst)
  exact ⟨hc,(hh.tendsto _).eventually (lt_mem_nhds hx)⟩

end Projection

end ThreeBody.Release.Escape
