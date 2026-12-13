module

public import ThreeBody.ActionMinimum

/-! # A general uniqueness test for late direct launches

If two durations give the same negative energy, the shorter duration
must satisfy a bound involving only energy and initial inertia. No
analyticity, differentiation of the minimizing orbit with respect to its
endpoints or control of a Jacobi field is assumed.
-/
@[expose] public section
noncomputable section
open Set
namespace ThreeBody
open Euler (Path)
open ThreeBody.Dilation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {u v b : ℝ} {p r : E} {R : ℝ → Path E}

namespace Schedule
def adjusted (D : Euler ι) (R : ℝ → Path E) (b t : ℝ) :=
  (R t).valueAt D t + b*t

variable (A : Schedule D p r R)
include A

lemma continuous_adjusted (b : ℝ) : ContinuousOn (adjusted D R b) (Ioi 0) := by
  have he := A.observed.fst
  have hd := A.observed.snd
  exact ((continuousOn_const.mul hd).sub ((continuousOn_const.mul he).mul continuousOn_id)).add
    (continuousOn_const.mul continuousOn_id)

omit [ProperSpace E] in
lemma minimum_test {T c : ℝ} (ht : 0 < T)
    (hm : IsMinOn (adjusted D R b) (Icc u v) T) :
    ThreeBody.Dilation.Test u v T ((‖p‖^2+‖r‖^2)/T) (energyCurve D R T) b c := by
  intro h L hs
  have hc := L.positive
  have ha := trial L (A.valid _ hc) (A.valid _ ht)
    ((A.x _ ht).trans (A.x _ hc).symm) ((A.y _ ht).trans (A.y _ hc).symm)
  rw [A.size ht] at ha
  have hl : adjusted D R b T ≤ adjusted D R b (changed T h) := hm hs
  unfold adjusted at hl
  unfold energyCurve
  have hh : changed T h-T = h*step T h := by unfold changed; ring
  linarith only [ha,hl,congrArg (fun x => (b-(R T).h D T)*x) hh]

theorem duplicate_bound (hu : 0 < u) (hv : u < v)
    (he : energyCurve D R u = b) (hf : energyCurve D R v = b) (hb : b ≤ 0) :
    2*(-b)*u^2 ≤ 3*(‖p‖^2+‖r‖^2) := by
  obtain ⟨T,hT,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hv.le)
    ((A.continuous_adjusted b).mono (fun _ h => hu.trans_le h.1))
  have ht := hu.trans_le hT.1
  have hh := Dilation.obstruction (j := (‖p‖^2+‖r‖^2)/T) (e := energyCurve D R T)
    (b := b) ht hT.1 hT.2 hv (fun h => h ▸ he) (fun h => h.symm ▸ hf)
    (fun _ _ => A.minimum_test ht hmin)
  have h₁ := mul_nonneg hh ht.le
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hT.1 2) (neg_nonneg.mpr hb)
  linarith only [h₁,h₂,div_mul_cancel₀ (‖p‖^2+‖r‖^2) ht.ne']

end Schedule

variable {M : Masses} {Q V W : Bodies E} {z : E}

/-- A necessary inequality for repeated energy. -/
theorem Collapse.duplicate_bound (H : Collapse M Q z u V) (G : Collapse M Q z v W)
    (hq : triangle Q) (hu : u < v) (he : M.energyOf Q V = b)
    (hf : M.energyOf Q W = b) (hb : b ≤ 0) :
    2*(-b)*u^2 ≤ 3*M.spread Q := by
  let x : Placement E := ⟨Q,hq⟩
  obtain ⟨F,h⟩ := M.exists_euler
  obtain ⟨R,A⟩ := schedule_exists F.frame ((F.triangle_iff _).mpr hq)
  have h₁ := (Placement.agrees M x h A H.due).symm.trans
    ((Placement.at_time M (x := x) H).trans he)
  have h₂ := (Placement.agrees M x h A G.due).symm.trans
    ((Placement.at_time M (x := x) G).trans hf)
  rw [M.spread_eq h]
  exact A.duplicate_bound H.due hu h₁ h₂ hb

theorem Collapse.only_late (H : Collapse M Q z u V) (G : Collapse M Q z v W)
    (hq : triangle Q) (he : M.energyOf Q V = b) (hf : M.energyOf Q W = b) (hb : b ≤ 0)
    (hu : 3*M.spread Q < 2*(-b)*u^2) (hv : 3*M.spread Q < 2*(-b)*v^2) :
    u = v ∧ V = W := by
  rcases lt_trichotomy u v with h|h|h
  · exact False.elim (hu.not_ge (H.duplicate_bound G hq h he hf hb))
  · subst v
    exact ⟨rfl,(physical_time M hq z H.due).unique H G⟩
  exact False.elim (hv.not_ge (G.duplicate_bound H hq h hf he hb))

end ThreeBody
