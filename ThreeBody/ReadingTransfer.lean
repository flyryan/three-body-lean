module

public import ThreeBody.ReadingOperator

/-! # Building an inverse certificate from a verified matrix and a derivative estimate -/
@[expose] public section
noncomputable section
namespace ThreeBody.Recovery.Stored

variable {u v : ℕ} {d : Data} {D L : ℤ} {J : Selection} {w : Inverse}
  {F : State → Report} {x : State}

/-- This is the remaining hypothesis on the encounter map. It contains
no inverse matrix, contraction constant or choice of missing readings. -/
def Model (d : Data) (D : ℤ) (F : State → Report) : Prop :=
  ∀ x ∈ domain (1/(D:ℝ)), DifferentiableAt ℝ F x ∧
    ∀ a, Tangent d D a (fderiv ℝ F x a)

def select (J : Selection) : Report →L[ℝ] (J → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (j.val : Slot)

def change (J : Selection) (w : Inverse) (A : State →L[ℝ] Report) : State →L[ℝ] State :=
  ContinuousLinearMap.id ℝ State - (operator J w).comp ((select J).comp A)

lemma derivative (hx : DifferentiableAt ℝ F x) (J : Selection) (w : Inverse) :
    HasFDerivAt (defect F J (operator J w)) (change J w (fderiv ℝ F x)) x := by
  have h := (select J).hasFDerivAt.comp x hx.hasFDerivAt
  exact (hasFDerivAt_id (𝕜:=ℝ) x).sub ((operator J w).hasFDerivAt.comp x h)

lemma differential_bound (hd : d.linear.length=12) (hg : d.quad.length=78)
    (hD : 0 < D) (hL : 0 < L) (hw : test d u v D L w = true) (hJ : Covered J u v)
    (A : State →L[ℝ] Report) (ha : ∀ a, Tangent d D a (A a)) :
    ‖change J w A‖ ≤ q L w.norm := by
  have he (a : State) (i : Fin 12) : |change J w A a i| ≤ q L w.norm * ‖a‖ := by
    change |a i - operator J w (restrict J (A a)) i| ≤ _
    rw [operator_restrict hw hJ]
    have hr := test_row hw i
    exact contraction hD hL hr.1 hd hg hr.2.2.2.2 (ha a)
  have hq : 0 ≤ q L w.norm := by
    let a : State := fun _ => 1
    have hn : a ≠ 0 := fun h => one_ne_zero (congrFun h (0:Fin 12))
    refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hn)
    rw [zero_mul]
    exact (abs_nonneg _).trans (he a 0)
  apply ContinuousLinearMap.opNorm_le_bound _ hq
  intro a
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact he a i

theorem certificate (hd : d.linear.length=12) (hg : d.quad.length=78)
    (hD : 0 < D) (hL : 0 < L) (hw : test d u v D L w = true)
    (hJ : Covered J u v) (h : Model d D F) :
    Nonempty (Certificate F J (1/(D:ℝ)) (L:ℝ)) := by
  refine ⟨⟨operator J w,q L w.norm,below hL (test_size hw).2,?_,?_,?_⟩⟩
  · refine (operator_norm hw J).trans (le_of_eq ?_)
    have hp := divisor_pos
    have ht : 0 < (L:ℝ) := by exact_mod_cast hL
    unfold q
    rw [sub_sub_cancel]
    field_simp
  · exact fun x hx => (derivative (h x hx).1 J w).differentiableAt
  intro z hz
  rw [(derivative (h z hz).1 J w).fderiv]
  exact differential_bound hd hg hD hL hw hJ _ (h z hz).2

end ThreeBody.Recovery.Stored
