module

public import ThreeBody.SpaceSphereAnalytic

/-! # Homogeneous polynomials represented by continuous multilinear maps -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

section
variable {D F G H : Type*}
variable [NormedAddCommGroup D] [NormedSpace ℝ D]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {d m : ℕ} {f g : D → F} {q : D → G}

/-- Evaluation on the diagonal of an ordered multilinear map. -/
def HPoly (d : ℕ) (f : D → F) : Prop := ∃ a : D [×d]→L[ℝ] F, ∀ v, a (fun _ => v) = f v

lemma HPoly.one (f : D →L[ℝ] F) : HPoly 1 f :=
  ⟨ContinuousMultilinearMap.ofSubsingleton ℝ D F (0:Fin 1) f,fun _ => rfl⟩

lemma HPoly.identity (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] :
    HPoly 1 (fun v : D => v) := HPoly.one (ContinuousLinearMap.id ℝ D)

lemma HPoly.zero (d : ℕ) : HPoly d (fun _ : D => (0:F)) := ⟨0,fun _ => rfl⟩

lemma HPoly.map (hf : HPoly d f) (L : F →L[ℝ] G) : HPoly d (fun v => L (f v)) := by
  obtain ⟨a,h⟩ := hf
  refine ⟨L.compContinuousMultilinearMap a,fun v => ?_⟩
  exact congrArg L (h v)

lemma HPoly.bilin (hf : HPoly d f) (hg : HPoly m q) (L : F →L[ℝ] G →L[ℝ] H) :
    HPoly (d+m) (fun v => L (f v) (q v)) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  let T : F →L[ℝ] D [×m]→L[ℝ] H :=
    ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin m => D) G H).flip b).comp L
  let c := (T.compContinuousMultilinearMap a).uncurrySum
  refine ⟨c.domDomCongr finSumFinEquiv,fun v => ?_⟩
  change L (a (fun _ => v)) (b (fun _ => v)) = _
  rw [ha,hb]

lemma HPoly.add (hf : HPoly d f) (hg : HPoly d g) :
    HPoly d (fun v => f v + g v) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun v => congrArg₂ (· + ·) (ha v) (hb v)⟩

lemma HPoly.sub (hf : HPoly d f) (hg : HPoly d g) :
    HPoly d (fun v => f v - g v) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a-b,fun v => congrArg₂ (· - ·) (ha v) (hb v)⟩

lemma HPoly.prod (hf : HPoly d f) (hq : HPoly d q) :
    HPoly d (fun v => (f v,q v)) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hq
  exact ⟨a.prod b,fun v => Prod.ext (ha v) (hb v)⟩

lemma HPoly.scale (hf : HPoly d f) (a : ℝ) :
    HPoly d (fun v => a • f v) := by
  obtain ⟨b,hb⟩ := hf
  exact ⟨a • b,fun v => congrArg (a • ·) (hb v)⟩

lemma HPoly.fst {f : D → F × G} (hf : HPoly d f) :
    HPoly d (fun v => (f v).1) := hf.map (ContinuousLinearMap.fst ℝ F G)

lemma HPoly.snd {f : D → F × G} (hf : HPoly d f) :
    HPoly d (fun v => (f v).2) := hf.map (ContinuousLinearMap.snd ℝ F G)

lemma HPoly.smul {a : D → ℝ} (ha : HPoly m a) (hf : HPoly d f) :
    HPoly (m+d) (fun v => a v • f v) :=
  ha.bilin hf (ContinuousLinearMap.lsmul ℝ ℝ)

lemma HPoly.mul {a b : D → ℝ} (ha : HPoly d a) (hb : HPoly m b) :
    HPoly (d+m) (fun v => a v * b v) := ha.bilin hb (ContinuousLinearMap.mul ℝ ℝ)

lemma HPoly.left {a : D → ℝ} (ha : HPoly d a) (b : ℝ) :
    HPoly d (fun v => b * a v) := ha.scale b

lemma HPoly.right {a : D → ℝ} (ha : HPoly d a) (b : ℝ) :
    HPoly d (fun v => a v * b) := by simpa only [mul_comm b] using ha.left b

lemma HPoly.divide {a : D → ℝ} (ha : HPoly d a) (b : ℝ) :
    HPoly d (fun v => a v / b) := by simpa only [div_eq_mul_inv] using ha.right b⁻¹

lemma HPoly.square {a : D → ℝ} (ha : HPoly d a) :
    HPoly (d+d) (fun v => a v ^ 2) := by simpa only [sq] using ha.mul ha

end

section
variable {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {d m : ℕ} {f g : D → F}

lemma HPoly.inner (hf : HPoly d f) (hg : HPoly m g) :
    HPoly (d+m) (fun v => ⟪f v,g v⟫) :=
  hf.bilin hg (innerSL ℝ)

lemma HPoly.normSq (hf : HPoly d f) : HPoly (d+d) (fun v => ‖f v‖^2) := by
  simpa only [real_inner_self_eq_norm_sq] using hf.inner hf

end

end ThreeBody.Space
