module

public import ThreeBody.SpaceAction

/-! # Equivariance of both parts of the gauged Hamiltonian field -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

lemma turn_X (g : Turn) (h : ℝ) (D : E) (u w : U) :
    X h D (turn g u) (turn g w) = turn g (X h D u w) := by
  rw [X,X,turn_Lt,map_add,map_smul,map_smul]

lemma turn_Y (g : Turn) (A : ℝ) (D : E) (u w : U) :
    Y A D (turn g u) (turn g w) = turn g (Y A D u w) := by
  rw [Y,Y,turn_Lt,map_sub,map_smul,map_smul]

lemma D₁_rotate (g : Turns) (M : Masses) (p : Phase) :
    D₁ M (rotate g p) = D₁ M p := by
  rw [D₁,D₁,r₃_rotate,r₂_rotate,b₂_rotate,b₃_rotate]

lemma A₁_rotate (g : Turns) (M : Masses) (e : ℝ) (p : Phase) :
    A₁ M e (rotate g p) = A₁ M e p := by
  rw [A₁,A₁,r₃_rotate,r₂_rotate,d₂_rotate,d₃_rotate,b₂_rotate,b₃_rotate]

lemma X₁_rotate (g : Turns) (M : Masses) (p : Phase) :
    X₁ M (rotate g p) = turn g.1 (X₁ M p) := by
  rw [X₁,r₂_rotate,r₃_rotate,D₁_rotate]
  exact turn_X _ _ _ _ _

lemma Y₁_rotate (g : Turns) (M : Masses) (e : ℝ) (p : Phase) :
    Y₁ M e (rotate g p) = turn g.1 (Y₁ M e p) := by
  rw [Y₁,D₁_rotate,A₁_rotate]
  exact turn_Y _ _ _ _ _

lemma D₂_rotate (g : Turns) (M : Masses) (p : Phase) :
    D₂ M (rotate g p) = D₂ M p := by
  rw [D₂,D₂,r₁_rotate,r₃_rotate,b₃_rotate,b₁_rotate]

lemma A₂_rotate (g : Turns) (M : Masses) (e : ℝ) (p : Phase) :
    A₂ M e (rotate g p) = A₂ M e p := by
  rw [A₂,A₂,r₁_rotate,r₃_rotate,d₃_rotate,d₁_rotate,b₃_rotate,b₁_rotate]

lemma X₂_rotate (g : Turns) (M : Masses) (p : Phase) :
    X₂ M (rotate g p) = turn g.2.1 (X₂ M p) := by
  rw [X₂,r₃_rotate,r₁_rotate,D₂_rotate]
  exact turn_X _ _ _ _ _

lemma Y₂_rotate (g : Turns) (M : Masses) (e : ℝ) (p : Phase) :
    Y₂ M e (rotate g p) = turn g.2.1 (Y₂ M e p) := by
  rw [Y₂,D₂_rotate,A₂_rotate]
  exact turn_Y _ _ _ _ _

lemma D₃_rotate (g : Turns) (M : Masses) (p : Phase) :
    D₃ M (rotate g p) = D₃ M p := by
  rw [D₃,D₃,r₂_rotate,r₁_rotate,b₁_rotate,b₂_rotate]

lemma A₃_rotate (g : Turns) (M : Masses) (e : ℝ) (p : Phase) :
    A₃ M e (rotate g p) = A₃ M e p := by
  rw [A₃,A₃,r₂_rotate,r₁_rotate,d₁_rotate,d₂_rotate,b₁_rotate,b₂_rotate]

lemma X₃_rotate (g : Turns) (M : Masses) (p : Phase) :
    X₃ M (rotate g p) = turn g.2.2 (X₃ M p) := by
  rw [X₃,r₁_rotate,r₂_rotate,D₃_rotate]
  exact turn_X _ _ _ _ _

lemma Y₃_rotate (g : Turns) (M : Masses) (e : ℝ) (p : Phase) :
    Y₃ M e (rotate g p) = turn g.2.2 (Y₃ M e p) := by
  rw [Y₃,D₃_rotate,A₃_rotate]
  exact turn_Y _ _ _ _ _

lemma delta_rotate (g : Turns) (M : Masses) (e : ℝ) (p : Phase) :
    delta M e (rotate g p) = delta M e p := by
  rw [delta,delta,R_rotate,X₁_rotate,X₂_rotate,X₃_rotate,Y₁_rotate,Y₂_rotate,Y₃_rotate]
  simp only [db,rotate_apply,turnTriple,turn_B]

theorem field_rotate (g : Turns) (M : Masses) (e : ℝ) (p : Phase) :
    field M e (rotate g p) = rotate g (field M e p) := by
  rw [field,field,X₁_rotate,X₂_rotate,X₃_rotate,Y₁_rotate,Y₂_rotate,Y₃_rotate,delta_rotate]
  simp only [rotate_apply,turnTriple,turn_Lt,map_sub,map_smul]

end ThreeBody.Space
