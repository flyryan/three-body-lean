module

public import ThreeBody.SpatialPack

/-! # A positive factor that protects both the height and the perimeter -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {v w₁ : ℝ → Sphere} {u b d : ℝ} {B A : Sphere}

def barrier (B : Sphere) := B.2.2 * R B.1

def factorRate (M : Masses) (e : ℝ) (B : Sphere) :=
  B.2.2 * rateR B.1 (field M e B.1) - 3 * chi M e B

lemma rateR_sub (p q r : Phase) :
    rateR p (q-r) = rateR p q - rateR p r := by
  simp only [rateR,Prod.fst_sub,Prod.snd_sub,inner_sub_right]
  ring

lemma rateR_self (p : Phase) : rateR p p = 2 * R p := by
  simp only [rateR,real_inner_self_eq_norm_sq,R,r₁,r₂,r₃]
  ring

lemma rateR_first (p q r : Phase) (h : q.1 = r.1) : rateR p q = rateR p r := by
  simp only [rateR,h]

lemma sphere_rateR (M : Masses) (e : ℝ) (B : Sphere) :
    rateR B.1 (sphereField M e B).1 =
      R B.1 * (B.2.2 * rateR B.1 (field M e B.1) - 2 * chi M e B) := by
  rw [rateR_first B.1 (sphereField M e B).1
      (B.2.2 • R B.1 • field M e B.1 - chi M e B • B.1) (sphere_roots M e B),
    rateR_sub,rateR_smul,rateR_smul,rateR_smul,rateR_self]
  ring

lemma factor_cont (M : Masses) (e : ℝ) : Continuous (factorRate M e) := by
  apply continuous_iff_continuousAt.mpr
  intro B
  have h₁ := (sphere_X₁ M B).continuousAt
  have h₂ := (sphere_X₂ M B).continuousAt
  have h₃ := (sphere_X₃ M B).continuousAt
  have hc := (sphere_chi M e B).continuousAt
  unfold factorRate rateR field
  fun_prop

lemma factor_bounded (M : Masses) (e : ℝ) :
    ∃ c ≤ 0, ∀ B : Sphere, ‖B‖ ≤ 1 → c ≤ factorRate M e B := by
  obtain ⟨c,hc⟩ := (isCompact_closedBall (0:Sphere) 1).bddBelow_image
    (factor_cont M e).continuousOn
  exact ⟨min c 0,min_le_right _ _,fun B hB => (min_le_left _ _).trans
    (hc (mem_image_of_mem _ (by simpa only [Metric.mem_closedBall,dist_zero_right] using hB)))⟩

lemma barrier_deriv (h : HasDerivAt v (k • sphereField M e (v u)) u) :
    HasDerivAt (fun s => barrier (v s)) (k * factorRate M e (v u) * barrier (v u)) u := by
  have hh : HasDerivAt (fun s => (v s).2.2) (k * (sphereField M e (v u)).2.2) u := h.snd.snd
  have hp : HasDerivAt (fun s => (v s).1) (k • (sphereField M e (v u)).1) u := h.fst
  have he := hh.mul (R_deriv hp)
  rw [rateR_smul,sphere_rateR,sphere_height] at he
  convert! he using 1
  unfold factorRate barrier
  ring

end ThreeBody.Space
