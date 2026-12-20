import ShearFinal

/-! A plane contains a state when it contains its four relative vectors. -/
namespace Three.SpanSpace
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}


def below (r t : Snapshot) := ∀ n : V ℝ, Frame.inPlane n r → Frame.inPlane n t

def saturated (m : Data) (h : ℝ) (ℓ : V ℝ) (S : Set Snapshot) :=
  ∀ r∈S, ∀ t∈m.shell h ℓ, below r t → t∈S

lemma columns : Frame.inPlane n r ↔ ∀ i, Shape.vectors r i ⋆₃ n=0 := by
  refine ⟨?_,fun a => ⟨a 0,a 1,a 2,a 3⟩⟩
  intro a i
  fin_cases i
  · exact a.1
  · exact a.2.1
  · exact a.2.2.1
  exact a.2.2.2

lemma scaled (k : Frame.inPlane n r) (a : ℝ) : Frame.inPlane (a • n) r := by
  apply columns.mpr
  intro i
  rw [dot_mul,columns.mp k i,mul_zero]

lemma parallel (k : Frame.inPlane n r) : n ×₃ area r=0 := by
  change n ×₃ ((r.1.b-r.1.a) ×₃ (r.1.c-r.1.b))=0
  rw [double_cross,dot_comm n,dot_comm n,k.1,k.2.1,zero_smul,zero_smul,sub_zero]

lemma normal (a : n≠0) (k : Frame.inPlane n r) : Frame.inPlane (area r) r := by
  obtain ⟨b,w⟩ := tilt_real a (parallel k)
  rw [w]
  exact scaled k b

lemma reduce (a : area r≠0) (k : Frame.inPlane (area r) r₀) : below r r₀ := by
  intro n h
  obtain ⟨b,w⟩ := tilt_real a (show area r ×₃ n=0 by rw [cross_flip,parallel h,neg_zero])
  rw [w]
  exact scaled k b

end
end Three.SpanSpace
