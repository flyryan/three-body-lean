module

public import ThreeBody.SpaceMajorRates

/-! # The 12 and 39 norm budgets for the two degrees of the sphere field -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

section
variable {D F G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {d : ℕ} {a : ℝ} {f : D → F} {g : D → G}

lemma Major.prodEq (hf : Major d a f) (hg : Major d a g) :
    Major d a (fun v => (f v,g v)) := (hf.prod hg).mono (max_le le_rfl le_rfl)

end

lemma budget_ell : Major 8 3 ell := (budget_R.mul budget_vol).mono (by norm_num)

lemma budget_root₁ (M : Masses) (e : ℝ) :
    Major 8 (3 * (α₁ M/2)) (fun v => (n M e v).1.1) :=
  (budget_height.smul (budget_R.smul (budget_X₁ M))).mono (le_of_eq (by ring))

lemma budget_rate₁ (M : Masses) (e : ℝ) :
    Major 8 (3*kick₁ M e + 6*fieldWeight M e) (fun v => (n M e v).2.1) := by
  refine (budget_height.smul ((budget_R.smul (budget_Y₁ M e)).sub
    ((budget_phase.fst.fst.cotangent (budget_shift M e)).scale 2))).mono ?_
  rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact le_of_eq (by ring)


lemma budget_root₂ (M : Masses) (e : ℝ) :
    Major 8 (3 * (α₂ M/2)) (fun v => (n M e v).1.2.1) :=
  (budget_height.smul (budget_R.smul (budget_X₂ M))).mono (le_of_eq (by ring))

lemma budget_rate₂ (M : Masses) (e : ℝ) :
    Major 8 (3*kick₂ M e + 6*fieldWeight M e) (fun v => (n M e v).2.2.1) := by
  refine (budget_height.smul ((budget_R.smul (budget_Y₂ M e)).sub
    ((budget_phase.fst.snd.fst.cotangent (budget_shift M e)).scale 2))).mono ?_
  rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact le_of_eq (by ring)


lemma budget_root₃ (M : Masses) (e : ℝ) :
    Major 8 (3 * (α₃ M/2)) (fun v => (n M e v).1.2.2) :=
  (budget_height.smul (budget_R.smul (budget_X₃ M))).mono (le_of_eq (by ring))

lemma budget_rate₃ (M : Masses) (e : ℝ) :
    Major 8 (3*kick₃ M e + 6*fieldWeight M e) (fun v => (n M e v).2.2.2) := by
  refine (budget_height.smul ((budget_R.smul (budget_Y₃ M e)).sub
    ((budget_phase.fst.snd.snd.cotangent (budget_shift M e)).scale 2))).mono ?_
  rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact le_of_eq (by ring)

lemma budget_n (M : Masses) (e : ℝ) : Major 8 (12*fieldWeight M e) (n M e) := by
  have x₁ := (budget_root₁ M e).mono (b := 12*fieldWeight M e)
    (by linarith only [budget_pair₁ M e, (budget_Y₁ M e).nonneg, fieldWeight_pos M e])
  have y₁ := (budget_rate₁ M e).mono (b := 12*fieldWeight M e)
    (by linarith only [budget_pair₁ M e, weight₁_pos M])
  have x₂ := (budget_root₂ M e).mono (b := 12*fieldWeight M e)
    (by linarith only [budget_pair₂ M e, (budget_Y₂ M e).nonneg, fieldWeight_pos M e])
  have y₂ := (budget_rate₂ M e).mono (b := 12*fieldWeight M e)
    (by linarith only [budget_pair₂ M e, weight₂_pos M])
  have x₃ := (budget_root₃ M e).mono (b := 12*fieldWeight M e)
    (by linarith only [budget_pair₃ M e, (budget_Y₃ M e).nonneg, fieldWeight_pos M e])
  have y₃ := (budget_rate₃ M e).mono (b := 12*fieldWeight M e)
    (by linarith only [budget_pair₃ M e, weight₃_pos M])
  exact (x₁.prodEq (x₂.prodEq x₃)).prodEq (y₁.prodEq (y₂.prodEq y₃))

lemma budget_chi (M : Masses) (e : ℝ) : Major 9 (39*fieldWeight M e) (chi M e) := by
  have x₁ := budget_phase.fst.fst.inner (budget_root₁ M e)
  have y₁ := budget_phase.snd.fst.inner (budget_rate₁ M e)
  have x₂ := budget_phase.fst.snd.fst.inner (budget_root₂ M e)
  have y₂ := budget_phase.snd.snd.fst.inner (budget_rate₂ M e)
  have x₃ := budget_phase.fst.snd.snd.inner (budget_root₃ M e)
  have y₃ := budget_phase.snd.snd.snd.inner (budget_rate₃ M e)
  refine ((((((x₁.add x₂).add x₃).add y₁).add y₂).add y₃).add
    (budget_time.mul budget_ell)).mono ?_
  linarith only [budget_pair₁ M e, budget_pair₂ M e, budget_pair₃ M e, weight_ge M e]

lemma budget_outer (M : Masses) (e : ℝ) : Major 8 (12*fieldWeight M e) (outerPart M e) := by
  refine (budget_n M e).prodEq ((budget_ell.mono ?_).prodEq ((Major.zero 8).mono ?_))
  · linarith only [weight_ge M e]
  · linarith only [weight_ge M e]

lemma budget_normal (M : Masses) (e : ℝ) : Major 10 (39*fieldWeight M e) (normalPart M e) := by
  have h : Major 9 (39*fieldWeight M e) (fun v => -chi M e v) := by
    simpa only [neg_one_mul,abs_neg,abs_one,one_mul] using (budget_chi M e).left (-1)
  exact (h.smul (Major.identity Sphere)).mono (le_of_eq (by ring))

theorem sphere_budgets (M : Masses) (e : ℝ) :
    ∃ (A : Sphere [×8]→L[ℝ] Sphere) (B : Sphere [×10]→L[ℝ] Sphere),
      ‖A‖ ≤ 12 * fieldWeight M e ∧ ‖B‖ ≤ 39 * fieldWeight M e ∧
      ∀ v : Sphere, sphereField M e v = A (fun _ => v) + B (fun _ => v) := by
  obtain ⟨A,hA,he⟩ := budget_outer M e
  obtain ⟨B,hB,hf⟩ := budget_normal M e
  exact ⟨A,B,hA,hB,fun v => by rw [he,hf,sphere_split]⟩

end ThreeBody.Space
