module

public import ThreeBody.SpaceReverse

/-! # Reversibility of the gauged field -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

lemma X_neg (h : ℝ) (D : E) (u w : U) :
    X h (-D) u (-w) = -X h D u w := by
  have hD : Lt u (-D) = -Lt u D := map_neg (Ltmap u) D
  rw [X,X,hD]
  module

lemma Y_neg (A : ℝ) (D : E) (u w : U) :
    Y A (-D) u (-w) = Y A D u w := by
  have hD : Lt (-w) (-D) = Lt w D := by
    change Ltmap (-w) (-D) = Ltmap w D
    simp
  rw [Y,Y,hD]

lemma db_neg (u w x y : U) : db u (-w) (-x) y = db u w x y := by
  have h : L (-x) (-w) = L x w := by
    change Lmap (-x) (-w) = Lmap x w
    simp
  unfold db B
  rw [h]

lemma D₁_rev (M : Masses) (p : Phase) : D₁ M (rev p) = -D₁ M p := by
  rw [D₁,D₁,r₃_rev,r₂_rev,b₂_rev,b₃_rev]
  module

lemma A₁_rev (M : Masses) (e : ℝ) (p : Phase) : A₁ M e (rev p) = A₁ M e p := by
  rw [A₁,A₁,r₃_rev,r₂_rev,d₂_rev,d₃_rev,b₂_rev,b₃_rev,
    inner_neg_left,inner_neg_right,neg_neg]

lemma X₁_rev (M : Masses) (p : Phase) : X₁ M (rev p) = -X₁ M p := by
  rw [X₁,D₁_rev]
  exact X_neg _ _ _ _

lemma Y₁_rev (M : Masses) (e : ℝ) (p : Phase) : Y₁ M e (rev p) = Y₁ M e p := by
  rw [Y₁,D₁_rev,A₁_rev]
  exact Y_neg _ _ _ _

lemma D₂_rev (M : Masses) (p : Phase) : D₂ M (rev p) = -D₂ M p := by
  rw [D₂,D₂,r₁_rev,r₃_rev,b₃_rev,b₁_rev]
  module

lemma A₂_rev (M : Masses) (e : ℝ) (p : Phase) : A₂ M e (rev p) = A₂ M e p := by
  rw [A₂,A₂,r₁_rev,r₃_rev,d₃_rev,d₁_rev,b₃_rev,b₁_rev,
    inner_neg_left,inner_neg_right,neg_neg]

lemma X₂_rev (M : Masses) (p : Phase) : X₂ M (rev p) = -X₂ M p := by
  rw [X₂,D₂_rev]
  exact X_neg _ _ _ _

lemma Y₂_rev (M : Masses) (e : ℝ) (p : Phase) : Y₂ M e (rev p) = Y₂ M e p := by
  rw [Y₂,D₂_rev,A₂_rev]
  exact Y_neg _ _ _ _

lemma D₃_rev (M : Masses) (p : Phase) : D₃ M (rev p) = -D₃ M p := by
  rw [D₃,D₃,r₂_rev,r₁_rev,b₁_rev,b₂_rev]
  module

lemma A₃_rev (M : Masses) (e : ℝ) (p : Phase) : A₃ M e (rev p) = A₃ M e p := by
  rw [A₃,A₃,r₂_rev,r₁_rev,d₁_rev,d₂_rev,b₁_rev,b₂_rev,
    inner_neg_left,inner_neg_right,neg_neg]

lemma X₃_rev (M : Masses) (p : Phase) : X₃ M (rev p) = -X₃ M p := by
  rw [X₃,D₃_rev]
  exact X_neg _ _ _ _

lemma Y₃_rev (M : Masses) (e : ℝ) (p : Phase) : Y₃ M e (rev p) = Y₃ M e p := by
  rw [Y₃,D₃_rev,A₃_rev]
  exact Y_neg _ _ _ _

lemma delta_rev (M : Masses) (e : ℝ) (p : Phase) : delta M e (rev p) = delta M e p := by
  rw [delta,delta,R_rev,X₁_rev,X₂_rev,X₃_rev,Y₁_rev,Y₂_rev,Y₃_rev]
  simp only [rev_apply,Prod.fst_neg,Prod.snd_neg,db_neg]

theorem field_rev (M : Masses) (e : ℝ) (p : Phase) :
    field M e (rev p) = -rev (field M e p) := by
  rw [field,field,X₁_rev,X₂_rev,X₃_rev,Y₁_rev,Y₂_rev,Y₃_rev,delta_rev]
  simp only [rev_apply,Prod.ext_iff,Prod.fst_neg,Prod.snd_neg,neg_neg,and_self]

end ThreeBody.Space
