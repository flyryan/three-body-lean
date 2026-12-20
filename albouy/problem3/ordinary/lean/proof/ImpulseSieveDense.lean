import ImpulseSievePolynomial
import Mathlib.Analysis.Analytic.Uniqueness

/-! The open dense polynomial test and velocity choices for two fixed edges. -/
namespace Three.ImpulseSieve
noncomputable section
open RealPhase hiding State
open Filter Topology ImpulseGeometry ImpulseBridge
open MvPolynomial
variable {Q W : Point → Point}

local instance edgeCount : Fintype Edge where
  elems := {.x,.y,.z}
  complete := by intro i; cases i <;> simp

lemma combine (a : CoordinateInput Q) (b : CoordinateInput W)
    (x : ∀ e, ∃ v, area (Q v) (W v) e ≠ 0)
    (y : ∀ e f, e≠f → ∃ v, speed (W v) e ≠ speed (W v) f)
    (z : ∀ e f, e≠f → ∃ v, gap (Q v) (W v) e f ≠ 0) :
    ∀ᶠ v in RealPhase.generic, Pass (Q v) (W v) := by
  have t : ∀ᶠ v in RealPhase.generic, ∀ e, area (Q v) (W v) e ≠ 0 :=
    eventually_all.mpr fun e => frequent_area a b (x e)
  have u : ∀ᶠ v in RealPhase.generic,
      ∀ e f, e≠f → speed (W v) e ≠ speed (W v) f :=
    eventually_all.mpr fun e => eventually_all.mpr fun f => eventually_all.mpr fun h =>
      frequent_speed b (y e f h)
  have w : ∀ᶠ v in RealPhase.generic,
      ∀ e f, e≠f → gap (Q v) (W v) e f ≠ 0 :=
    eventually_all.mpr fun e => eventually_all.mpr fun f => eventually_all.mpr fun h =>
      frequent_gap a b (z e f h)
  filter_upwards [t,u,w] with v l r s using ⟨l,r,s⟩

theorem polynomial (p : Poly ℝ) (y : Point) : AnalyticAt ℝ (fun v => eval v p) y := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    exact hp.mul ((show Point →L[ℝ] ℝ from ContinuousLinearMap.proj i).analyticAt _)

theorem available {P : Point → Prop} (h : ∀ᶠ v in RealPhase.generic, P v) :
    ∃ p : Poly ℝ, p≠0 ∧ IsOpen {v | eval v p ≠ 0} ∧ Dense {v | eval v p ≠ 0} ∧
      ∀ v : Point, eval v p ≠ 0 → P v := by
  obtain ⟨p,hp,g⟩ := h
  have d : AnalyticOnNhd ℝ (fun v => eval v p) Set.univ := fun v _ => polynomial p v
  refine ⟨p,hp,(isOpen_ne (x:=(0:ℝ))).preimage (show Continuous (fun v => eval v p) from
    continuous_iff_continuousAt.mpr fun v => (polynomial p v).continuousAt),?_,g⟩
  intro x
  rw [mem_closure_iff_frequently]
  intro e
  have eq : (fun v => eval v p) =ᶠ[𝓝 x] (fun _ => 0) :=
    e.mono fun v hv => not_ne_iff.mp hv
  have w := d.eq_of_eventuallyEq (fun _ _ => analyticAt_const) eq
  apply hp
  apply MvPolynomial.funext
  intro v
  rw [map_zero]
  exact congrFun w v

variable {q v : Point} {a b x y : V ℝ}

lemma some_pole (h : x≠0) : ∃ r s : V ℝ, (r ×₃ s) ⋆₃ x ≠ 0 := by
  by_contra! t
  have a := t (unit 1) (unit 2)
  have b := t (unit 2) (unit 0)
  have c := t (unit 0) (unit 1)
  simp [unit,cross,dot3] at a b c
  exact h (by funext i; fin_cases i <;> simp [a,b,c])

lemma oblique (ha : a≠0) (hb : b≠0) :
    ∃ y : V ℝ, y ⋆₃ a ≠ 0 ∧ y ×₃ b ≠ 0 := by
  by_cases p : a ×₃ b ≠ 0
  · exact ⟨a,self_ne ha,p⟩
  replace p := not_ne_iff.mp p
  obtain ⟨r,s,h⟩ := some_pole hb
  rw [cycle_dot] at h
  have hs : s ×₃ b ≠ 0 := fun e => h (by rw [e,zero_dot])
  by_cases g : s ⋆₃ a ≠ 0
  · exact ⟨s,g,hs⟩
  refine ⟨s+a,?_,?_⟩
  · rw [add_dot,not_ne_iff.mp g,zero_add]
    exact self_ne ha
  · rwa [sum_cross,p,add_zero]

lemma orthogonal_pair (h : y ⋆₃ a ≠ 0) (k : y ×₃ b ≠ 0) :
    let x := y ×₃ b
    contrast (x ×₃ y) x y a b ≠ 0 := by
  let x := y ×₃ b
  have hx : x ≠ 0 := k
  have hy : y ≠ 0 := fun e => h (by rw [e,zero_dot])
  have d : x ⋆₃ y = 0 := cross_dot_l _ _
  have e : x ⋆₃ b = 0 := cross_dot_r _ _
  have j : (x ×₃ y) ⋆₃ b ≠ 0 := by
    rw [cycle_dot]
    exact self_ne hx
  have u : (x ×₃ y) ×₃ x = norm2 x • y := by
    rw [cross_double,d,zero_smul,sub_zero]
    rfl
  have w : ((x ×₃ y) ×₃ y) ⋆₃ b = 0 := by
    rw [cross_double,dot_comm y x,d,zero_smul,sub_dot,zero_dot,mul_dot,e,mul_zero,sub_zero]
  change contrast (x ×₃ y) x y a b ≠ 0
  rw [contrast,numer,numer,w,zero_pow (by decide : (2:ℕ)≠0),zero_mul,sub_zero,u,mul_dot]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (self_ne hx) h)) (positive hy j).ne'

end
end Three.ImpulseSieve
