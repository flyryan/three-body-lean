module

public import ThreeBody.SpaceMeterData

/-! # Cyclic edge coordinates and bounds inherited from the sphere -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Meter
variable {M : Masses} {e b s t x y a P L : ℝ} {z : ℝ → Phase} {p : Phase} {v w : Sphere}

def entry (i : Fin 3) (b : Bodies U) : U :=
  if i = 0 then b.1 else if i = 1 then b.2.1 else b.2.2

def root (i : Fin 3) (v : Sphere) := entry i v.1.1
def momentum (i : Fin 3) (v : Sphere) := entry i v.1.2
def edge (i : Fin 3) (v : Sphere) := ‖root i v‖^2
def coeff (M : Masses) (i : Fin 3) :=
  if i = 0 then c₁ M else if i = 1 then c₂ M else c₃ M

lemma coeff_le (M : Masses) (i : Fin 3) :
    min (c₁ M) (min (c₂ M) (c₃ M)) ≤ coeff M i := by
  unfold coeff
  split
  · exact min_le_left _ _
  split
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

lemma entry_le (i : Fin 3) (b : Bodies U) : ‖entry i b‖ ≤ ‖b‖ := by
  unfold entry
  split
  · exact norm_fst_le _
  split
  · exact (norm_fst_le b.2).trans (norm_snd_le _)
  · exact (norm_snd_le b.2).trans (norm_snd_le _)

lemma root_le (i : Fin 3) (v : Sphere) : ‖root i v‖ ≤ ‖v‖ :=
  (entry_le _ _).trans ((norm_fst_le v.1).trans (norm_fst_le _))

lemma momentum_le (i : Fin 3) (v : Sphere) : ‖momentum i v‖ ≤ ‖v‖ :=
  (entry_le _ _).trans ((norm_snd_le v.1).trans (norm_fst_le _))

lemma root_change (i : Fin 3) (v w : Sphere) :
    ‖root i v - root i w‖ ≤ ‖v-w‖ := by
  have he : root i v - root i w = root i (v-w) := by fin_cases i <;> rfl
  rw [he]
  exact root_le i _

lemma edge_change (i : Fin 3) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |edge i v - edge i w| ≤ 2*‖v-w‖ := by
  have he (a b : ℝ) : a^2-b^2 = (a+b)*(a-b) := by ring
  rw [edge,edge,he,abs_mul,abs_of_nonneg
    (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (by linarith only [(root_le i v).trans hv,(root_le i w).trans hw])
    ((abs_norm_sub_norm_le _ _).trans (root_change i _ _)) (abs_nonneg _) (by norm_num)

lemma length_sum (i : Fin 3) (v : Sphere) :
    R v.1 = edge i v + edge (i+1) v + edge (i+2) v := by
  fin_cases i
  · rfl
  · change r₁ _ + r₂ _ + r₃ _ = r₂ v.1 + r₃ v.1 + r₁ v.1
    ring
  · change r₁ _ + r₂ _ + r₃ _ = r₃ v.1 + r₁ v.1 + r₂ v.1
    ring

lemma volume_product (i : Fin 3) (v : Sphere) :
    vol v.1 = edge i v * edge (i+1) v * edge (i+2) v := by
  fin_cases i
  · rfl
  · change r₁ _ * r₂ _ * r₃ _ = r₂ v.1 * r₃ v.1 * r₁ v.1
    ring
  · change r₁ _ * r₂ _ * r₃ _ = r₃ v.1 * r₁ v.1 * r₂ v.1
    ring

lemma root_deriv {u : ℝ → Sphere} (i : Fin 3) (h : HasDerivAt u v t) :
    HasDerivAt (fun x => root i (u x)) (root i v) t := by
  fin_cases i
  · exact h.fst.fst.fst
  · exact h.fst.fst.snd.fst
  · exact h.fst.fst.snd.snd

end Meter

end ThreeBody.Space
