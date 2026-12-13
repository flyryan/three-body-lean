module

public import ThreeBody.SpaceOrbit

/-! # Three independent circle rotations and the physical projection -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

def turnTriple (g : Turns) (v : Bodies U) : Bodies U :=
  (turn g.1 v.1,turn g.2.1 v.2.1,turn g.2.2 v.2.2)

def rotate (g : Turns) : Phase →L[ℝ] Phase := LinearMap.toContinuousLinearMap {
  toFun := fun p => (turnTriple g p.1,turnTriple g p.2)
  map_add' := by intro p q; simp [turnTriple]
  map_smul' := by intro k p; simp [turnTriple,Prod.smul_mk] }

lemma rotate_apply (g : Turns) (p : Phase) :
    rotate g p = (turnTriple g p.1,turnTriple g p.2) := rfl

lemma r₁_rotate (g : Turns) (p : Phase) : r₁ (rotate g p) = r₁ p := by
  simp only [r₁,rotate_apply,turnTriple,turn_norm]

lemma d₁_rotate (g : Turns) (M : Masses) (p : Phase) :
    d₁ M (rotate g p) = d₁ M p := by
  simp only [d₁,rotate_apply,turnTriple,turn_norm]

lemma b₁_rotate (g : Turns) (p : Phase) : b₁ (rotate g p) = b₁ p :=
  turn_B g.1 _ _

lemma r₂_rotate (g : Turns) (p : Phase) : r₂ (rotate g p) = r₂ p := by
  simp only [r₂,rotate_apply,turnTriple,turn_norm]

lemma d₂_rotate (g : Turns) (M : Masses) (p : Phase) :
    d₂ M (rotate g p) = d₂ M p := by
  simp only [d₂,rotate_apply,turnTriple,turn_norm]

lemma b₂_rotate (g : Turns) (p : Phase) : b₂ (rotate g p) = b₂ p :=
  turn_B g.2.1 _ _

lemma r₃_rotate (g : Turns) (p : Phase) : r₃ (rotate g p) = r₃ p := by
  simp only [r₃,rotate_apply,turnTriple,turn_norm]

lemma d₃_rotate (g : Turns) (M : Masses) (p : Phase) :
    d₃ M (rotate g p) = d₃ M p := by
  simp only [d₃,rotate_apply,turnTriple,turn_norm]

lemma b₃_rotate (g : Turns) (p : Phase) : b₃ (rotate g p) = b₃ p :=
  turn_B g.2.2 _ _

lemma R_rotate (g : Turns) (p : Phase) : R (rotate g p) = R p := by
  rw [R,r₁_rotate,r₂_rotate,r₃_rotate,R]

lemma vol_rotate (g : Turns) (p : Phase) : vol (rotate g p) = vol p := by
  rw [vol,r₁_rotate,r₂_rotate,r₃_rotate,vol]

lemma pos_rotate (g : Turns) (M : Masses) (p : Phase) : pos M (rotate g p) = pos M p := by
  simp only [pos,rotate_apply,turnTriple,turn_Q]

lemma vel_rotate (g : Turns) (M : Masses) (p : Phase) : vel M (rotate g p) = vel M p := by
  simp only [vel,P₁,P₂,P₃,rotate_apply,turnTriple,turn_P]

lemma K_rotate (g : Turns) (M : Masses) (e : ℝ) (p : Phase) :
    K M e (rotate g p) = K M e p := by
  simp only [K,r₁_rotate,r₂_rotate,r₃_rotate,d₁_rotate,d₂_rotate,d₃_rotate,
    b₁_rotate,b₂_rotate,b₃_rotate,vol_rotate]

theorem Valid.rotate (H : Valid M e p) (g : Turns) : Valid M e (Space.rotate g p) := by
  refine ⟨(K_rotate _ _ _ _).trans H.energy,?_,?_,?_⟩
  · simp only [closure,rotate_apply,turnTriple,turn_Q]
    exact H.closed
  · simp only [fiber,rotate_apply,turnTriple,turn_J,turn_inner]
    exact H.horizontal
  · rw [gauge,b₁_rotate,b₂_rotate,b₃_rotate]
    exact H.balanced

end ThreeBody.Space
