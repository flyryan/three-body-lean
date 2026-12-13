module

public import ThreeBody.SpaceHopf

/-! # Bilinear maps, fiber rotation and derivatives -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

lemma Lt_add (u v : U) (x : E) : Lt (u+v) x = Lt u x + Lt v x := by
  ext i
  fin_cases i <;> simp [Lt] <;> ring

lemma Lt_smul (c : ℝ) (u : U) (x : E) : Lt (c • u) x = c • Lt u x := by
  ext i
  fin_cases i <;> simp [Lt] <;> ring

lemma Lt_add_right (u : U) (x y : E) : Lt u (x+y) = Lt u x + Lt u y := by
  ext i
  fin_cases i <;> simp [Lt] <;> ring

lemma Lt_smul_right (c : ℝ) (u : U) (x : E) : Lt u (c • x) = c • Lt u x := by
  ext i
  fin_cases i <;> simp [Lt] <;> ring

def Lmap : U →L[ℝ] U →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := U) (F' := E)).toLinearMap.comp
    (LinearMap.mk₂ ℝ L L_add L_smul L_add_right L_smul_right))

def Ltmap : U →L[ℝ] E →L[ℝ] U :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := U)).toLinearMap.comp
    (LinearMap.mk₂ ℝ Lt Lt_add Lt_smul Lt_add_right Lt_smul_right))

def Jmap : U →L[ℝ] U := LinearMap.toContinuousLinearMap {
  toFun := J
  map_add' := by
    intro u v
    ext i
    fin_cases i <;> simp [J] <;> ring
  map_smul' := by
    intro c u
    ext i
    fin_cases i <;> simp [J] }

lemma L_deriv {u v : ℝ → U} {x y : U} {t : ℝ}
    (hu : HasDerivAt u x t) (hv : HasDerivAt v y t) :
    HasDerivAt (fun s => L (u s) (v s)) (L x (v t) + L (u t) y) t :=
  (Lmap.hasFDerivAt.comp_hasDerivAt t hu).clm_apply hv

lemma J_deriv {u : ℝ → U} {x : U} {t : ℝ} (hu : HasDerivAt u x t) :
    HasDerivAt (fun s => J (u s)) (J x) t :=
  Jmap.hasFDerivAt.comp_hasDerivAt t hu

lemma L_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : F → U} {p : F} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f p) (hg : ContDiffAt ℝ n g p) :
    ContDiffAt ℝ n (fun x => L (f x) (g x)) p :=
  (Lmap.contDiff.contDiffAt.comp p hf).clm_apply hg

lemma Lt_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → U} {g : F → E} {p : F} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f p) (hg : ContDiffAt ℝ n g p) :
    ContDiffAt ℝ n (fun x => Lt (f x) (g x)) p :=
  (Ltmap.contDiff.contDiffAt.comp p hf).clm_apply hg

end ThreeBody.Space
