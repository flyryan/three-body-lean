module

public import ThreeBody.SpaceDegree

/-! # Norm-controlled real multilinear presentations -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ContinuousMultilinearMap
variable {D F G H : Type*}
variable [NormedAddCommGroup D] [NormedSpace ℝ D]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {d m : ℕ} {a b : ℝ} {f g : D → F} {q : D → G}

/-- The degree is homogeneous, the bound is on an actual representing
multilinear map, without taking a supremum over a smaller real diagonal. -/
def Major (d : ℕ) (a : ℝ) (f : D → F) : Prop :=
  ∃ p : D [×d]→L[ℝ] F, ‖p‖ ≤ a ∧ ∀ v, p (fun _ => v) = f v

lemma Major.nonneg (hf : Major d a f) : 0 ≤ a := by
  obtain ⟨p,hp,_⟩ := hf
  exact (norm_nonneg _).trans hp

lemma Major.mono (hf : Major d a f) (hab : a ≤ b) : Major d b f := by
  obtain ⟨p,hp,he⟩ := hf
  exact ⟨p,hp.trans hab,he⟩

lemma Major.identity (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] :
    Major 1 1 (fun x : D => x) :=
  ⟨_, norm_ofSubsingleton_id_le ℝ D (0:Fin 1), fun _ => rfl⟩

lemma Major.zero (d : ℕ) : Major d 0 (fun _ : D => (0:F)) :=
  ⟨0,le_of_eq (norm_zero),fun _ => rfl⟩

lemma Major.map (hf : Major d a f) (L : F →L[ℝ] G) (hl : ∀ y, ‖L y‖ ≤ ‖y‖) :
    Major d a (fun v => L (f v)) := by
  have ha := hf.nonneg
  obtain ⟨p,hp,he⟩ := hf
  exact ⟨L.compContinuousMultilinearMap p,
    opNorm_le_bound ha (fun x => (hl _).trans (le_of_opNorm_le hp x)),
    fun v => congrArg L (he v)⟩

lemma Major.bilin (hf : Major d a f) (hq : Major m b q)
    (L : F →L[ℝ] G →L[ℝ] H) (hl : ∀ y z, ‖L y z‖ ≤ ‖y‖ * ‖z‖) :
    Major (d+m) (a*b) (fun v => L (f v) (q v)) := by
  have ha := hf.nonneg
  have hb := hq.nonneg
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨u,hu,hj⟩ := hq
  let T : F →L[ℝ] D [×m]→L[ℝ] H :=
    ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin m => D) G H).flip u).comp L
  let c := (T.compContinuousMultilinearMap p).uncurrySum
  refine ⟨c.domDomCongr finSumFinEquiv, ?_, fun v => ?_⟩
  · rw [norm_domDomCongr]
    apply opNorm_le_bound (mul_nonneg ha hb)
    intro v
    change ‖L (p (v ∘ Sum.inl)) (u (v ∘ Sum.inr))‖ ≤ _
    rw [Fintype.prod_sum_type]
    refine (hl _ _).trans ((mul_le_mul (le_of_opNorm_le hp _)
      (le_of_opNorm_le hu _) (norm_nonneg _) (by positivity)).trans ?_)
    simp only [Function.comp_apply]
    exact le_of_eq (by ring)
  · change L (p (fun _ => v)) (u (fun _ => v)) = _
    rw [he,hj]

lemma Major.add (hf : Major d a f) (hg : Major d b g) :
    Major d (a+b) (fun v => f v + g v) := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨u,hu,hj⟩ := hg
  exact ⟨p+u,(norm_add_le _ _).trans (add_le_add hp hu),
    fun v => congrArg₂ (· + ·) (he v) (hj v)⟩

lemma Major.sub (hf : Major d a f) (hg : Major d b g) :
    Major d (a+b) (fun v => f v - g v) := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨u,hu,hj⟩ := hg
  exact ⟨p-u,(norm_sub_le _ _).trans (add_le_add hp hu),
    fun v => congrArg₂ (· - ·) (he v) (hj v)⟩

lemma Major.prod (hf : Major d a f) (hq : Major d b q) :
    Major d (max a b) (fun v => (f v,q v)) := by
  have ha := hf.nonneg
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨u,hu,hj⟩ := hq
  refine ⟨p.prod u, opNorm_le_bound (ha.trans (le_max_left _ _)) ?_,
    fun v => Prod.ext (he v) (hj v)⟩
  intro v
  rw [ContinuousMultilinearMap.prod_apply,Prod.norm_def]
  exact max_le (le_of_opNorm_le (hp.trans (le_max_left _ _)) _)
    (le_of_opNorm_le (hu.trans (le_max_right _ _)) _)

lemma Major.scale (hf : Major d a f) (b : ℝ) : Major d (|b| * a) (fun v => b • f v) := by
  obtain ⟨p,hp,he⟩ := hf
  refine ⟨b • p, ?_, fun v => congrArg (b • ·) (he v)⟩
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)

end ThreeBody.Space
