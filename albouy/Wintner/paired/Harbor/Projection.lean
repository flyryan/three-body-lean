module

public import Harbor.Equations

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
def fit (X Y Z P Q : V ℝ) : V ℝ :=
  let N := X ⨯₃ Y
  (N ⬝ᵥ N)⁻¹ • ((Y ⬝ᵥ (N ⨯₃ Z)) • P - (X ⬝ᵥ (N ⨯₃ Z)) • Q)

lemma project (r : X ⨯₃ Y≠0) (o : (X ⨯₃ Y) ⬝ᵥ Z=0) : fit X Y Z X Y=Z := by
  have e:=cross_cross_eq_smul_sub_smul X Y ((X ⨯₃ Y) ⨯₃ Z)
  rw [cross_cross_eq_smul_sub_smul',o,zero_smul,zero_sub] at e
  unfold fit
  dsimp only
  rw [←neg_sub,←e,neg_neg,inv_smul_smul₀ (dot_pos r).ne']

lemma fit_sub (P Q P' Q' : V ℝ) :
    fit X Y Z (P-P') (Q-Q') = fit X Y Z P Q - fit X Y Z P' Q' := by
  simp only [fit,smul_sub]
  abel

lemma fit_scale (P Q : V ℝ) :
    fit X Y Z (a • P) (a • Q) = a • fit X Y Z P Q := by
  simp only [fit,smul_sub]
  rw [smul_comm _ a,smul_comm _ a]
  simp only [smul_comm a]

lemma Admits.fit_plane (e : Admits N H K L X A B) (f : Admits N H K L Y C F)
    (z : (X ⨯₃ Y) ⬝ᵥ Z=0) (nz : X ⨯₃ Y≠0) :
    Admits N H K L Z (fit X Y Z A C) (fit X Y Z B F) := by
  have g:=((e.smul (Y ⬝ᵥ ((X ⨯₃ Y) ⨯₃ Z))).sub (f.smul (X ⬝ᵥ ((X ⨯₃ Y) ⨯₃ Z)))).smul
    (((X ⨯₃ Y) ⬝ᵥ (X ⨯₃ Y))⁻¹)
  change Admits N H K L (fit X Y Z X Y) _ _ at g
  rw [project nz z] at g
  exact g

end Harbor
