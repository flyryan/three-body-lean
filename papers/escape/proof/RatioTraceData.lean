import RatioVertexFinal

/-! Length ratios and the two normal projections are equations in the physical phase ring. -/
namespace Three.RatioTrace
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RealPhase.Data.Trace RatioVertex
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ} {a : ℝ} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


def shape (t : Edge) (a : ℝ) (r : Snapshot) :=
  RealPhase.dist r.1.pair (Axial.right t)=a*RealPhase.dist r.1.pair (Axial.left t)

def flat (r : Snapshot) := ∀ i : Edge,area r ⋆₃ B i r.2.pair=0

lemma scale (b : ∀ r∈S,m.Valid r) (k : RingHom.ker φ=equationsOf S)
    (l : ∀ r∈S, shape t a r) :
    φ (rootVar (Axial.right t))=φ (sc a)*φ (rootVar (Axial.left t)) := by
  rw [←sub_eq_zero,←map_mul,←map_sub,←RingHom.mem_ker,k]
  rintro _ ⟨p,i,rfl⟩
  rw [map_sub,map_mul,read_scalar (b p i),Jacobi.root_value (b p i),
    Jacobi.root_value (b p i),sub_eq_zero]
  exact l p i

lemma test (t : Edge) (u : flat r) :
    let N := arm t r.1.pair ×₃ other t r.1.pair
    N ⋆₃ arm t r.2.pair=0 ∧ N ⋆₃ other t r.2.pair=0 := by
  dsimp only
  rw [RatioVertex.normal,show B .x r.1.pair ×₃ B .y r.1.pair=area r from rfl]
  have neg (x y : V ℝ) : (-x) ⋆₃ y= -(x ⋆₃ y) := by simp [dot3];ring
  have negr (x y : V ℝ) : x ⋆₃ (-y)= -(x ⋆₃ y) := by simp [dot3];ring
  unfold RatioVertex.arm RatioVertex.other
  split_ifs <;> simp only [neg,negr,show ∀ i,area r ⋆₃ B i r.2.pair=0 from u,
    neg_zero,and_self]

end
end Three.RatioTrace
