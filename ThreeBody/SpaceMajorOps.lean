module

public import ThreeBody.SpaceMajorant

/-! # Bilinear estimates for Hopf maps and real products -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

section
open ContinuousMultilinearMap
variable {D F G H : Type*}
variable [NormedAddCommGroup D] [NormedSpace ℝ D]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {d m : ℕ} {a b : ℝ} {f g : D → F} {q : D → G}

lemma Major.fst {f : D → F × G} (hf : Major d a f) :
    Major d a (fun v => (f v).1) :=
  hf.map (ContinuousLinearMap.fst ℝ F G) norm_fst_le

lemma Major.snd {f : D → F × G} (hf : Major d a f) :
    Major d a (fun v => (f v).2) :=
  hf.map (ContinuousLinearMap.snd ℝ F G) norm_snd_le

lemma Major.smul {c : D → ℝ} (hc : Major m b c) (hf : Major d a f) :
    Major (m+d) (b*a) (fun v => c v • f v) :=
  hc.bilin hf (ContinuousLinearMap.lsmul ℝ ℝ) (fun x y => (norm_smul x y).le)

lemma Major.mul {p q : D → ℝ} (hp : Major d a p) (hq : Major m b q) :
    Major (d+m) (a*b) (fun v => p v * q v) := hp.smul hq

lemma Major.left {p : D → ℝ} (hp : Major d a p) (b : ℝ) :
    Major d (|b| * a) (fun v => b * p v) := hp.scale b

lemma Major.right {p : D → ℝ} (hp : Major d a p) (b : ℝ) :
    Major d (a * |b|) (fun v => p v * b) := by
  simpa only [mul_comm b,mul_comm |b|] using hp.left b

lemma Major.divide {p : D → ℝ} (hp : Major d a p) (b : ℝ) :
    Major d (a / |b|) (fun v => p v / b) := by
  simpa only [div_eq_mul_inv,abs_inv] using hp.right b⁻¹

lemma Major.square {p : D → ℝ} (hp : Major d a p) :
    Major (d+d) (a^2) (fun v => p v ^ 2) := by simpa only [sq] using hp.mul hp
end

section
variable {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {d m : ℕ} {a b : ℝ} {f g : D → F}

lemma Major.inner (hf : Major d a f) (hg : Major m b g) :
    Major (d+m) (a*b) (fun v => ⟪f v,g v⟫) :=
  hf.bilin hg (innerSL ℝ) (fun x y => norm_inner_le_norm x y)

lemma Major.normSq (hf : Major d a f) : Major (d+d) (a^2) (fun v => ‖f v‖^2) := by
  simpa only [real_inner_self_eq_norm_sq,← sq] using hf.inner hf

lemma L_contract (u w : U) : ‖L u w‖ ≤ ‖u‖ * ‖w‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← real_inner_self_eq_norm_sq,adjoint,LtL,inner_sub_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm w,mul_pow]
  exact sub_le_self _ (mul_self_nonneg _)

lemma Lt_contract (u : U) (x : E) : ‖Lt u x‖ ≤ ‖u‖ * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Lt_norm,mul_pow]

lemma Major.hopf {u w : D → U} (hu : Major d a u) (hw : Major m b w) :
    Major (d+m) (a*b/2) (fun v => B (u v) (w v)) := by
  refine ((hu.bilin hw Lmap L_contract).scale (1/2:ℝ)).mono ?_
  rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  exact le_of_eq (by ring)

lemma Major.cotangent {u : D → U} {q : D → E} (hu : Major d a u) (hq : Major m b q) :
    Major (d+m) (a*b) (fun v => Lt (u v) (q v)) := hu.bilin hq Ltmap Lt_contract

end

end ThreeBody.Space
