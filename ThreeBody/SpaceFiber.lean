module

public import ThreeBody.SpaceRotations

/-! # Exactly one rotation orbit above ordinary physical data -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

variable {q : Phase}

lemma Valid.same_edges (H : Valid M e p) (I : Valid M e q) (hx : pos M p = pos M q) :
    Q p.1.1 = Q q.1.1 ∧ Q p.1.2.1 = Q q.1.2.1 ∧ Q p.1.2.2 = Q q.1.2.2 := by
  rw [← H.edges.1,← H.edges.2.1,← H.edges.2.2,hx]
  exact I.edges

lemma Valid.same_radii (H : Valid M e p) (I : Valid M e q) (hx : pos M p = pos M q) :
    r₁ p = r₁ q ∧ r₂ p = r₂ q ∧ r₃ p = r₃ q := by
  obtain ⟨a,b,c⟩ := H.same_edges I hx
  simp only [r₁,r₂,r₃,← Q_norm,a,b,c,and_self]

theorem Valid.turns (H : Valid M e p) (I : Valid M e q) (hv : 0 < vol p)
    (hx : pos M p = pos M q) (hy : vel M p = vel M q) : ∃ g : Turns, Space.rotate g p = q := by
  obtain ⟨x₁,x₂,x₃⟩ := H.same_edges I hx
  obtain ⟨a,b,c⟩ := H.same_radii I hx
  obtain ⟨y₁,y₂,y₃⟩ := balanced_unique M H.balanced I.balanced (R_pos hv) a b c hy
  obtain ⟨h₁,h₂,h₃⟩ := (vol_pos p).mp hv
  have p₁ : ⟪J p.1.1,p.2.1⟫ = 0 :=
    congrArg (fun u : Bodies ℝ => u.1) H.horizontal
  have q₁ : ⟪J q.1.1,q.2.1⟫ = 0 :=
    congrArg (fun u : Bodies ℝ => u.1) I.horizontal
  obtain ⟨g₁,u₁,w₁⟩ := fiber_joint h₁ x₁ p₁ q₁ y₁
  have p₂ : ⟪J p.1.2.1,p.2.2.1⟫ = 0 :=
    congrArg (fun u : Bodies ℝ => u.2.1) H.horizontal
  have q₂ : ⟪J q.1.2.1,q.2.2.1⟫ = 0 :=
    congrArg (fun u : Bodies ℝ => u.2.1) I.horizontal
  obtain ⟨g₂,u₂,w₂⟩ := fiber_joint h₂ x₂ p₂ q₂ y₂
  have p₃ : ⟪J p.1.2.2,p.2.2.2⟫ = 0 :=
    congrArg (fun u : Bodies ℝ => u.2.2) H.horizontal
  have q₃ : ⟪J q.1.2.2,q.2.2.2⟫ = 0 :=
    congrArg (fun u : Bodies ℝ => u.2.2) I.horizontal
  obtain ⟨g₃,u₃,w₃⟩ := fiber_joint h₃ x₃ p₃ q₃ y₃
  refine ⟨(g₁,g₂,g₃),?_⟩
  simp only [rotate_apply,turnTriple,u₁,u₂,u₃,w₁,w₂,w₃]

theorem Valid.orbit_iff (H : Valid M e p) (I : Valid M e q) (hv : 0 < vol p) :
    pos M p = pos M q ∧ vel M p = vel M q ↔ ∃ g : Turns, Space.rotate g p = q := by
  refine ⟨fun h => H.turns I hv h.1 h.2,?_⟩
  rintro ⟨g,rfl⟩
  exact ⟨(pos_rotate _ _ _).symm,(vel_rotate _ _ _).symm⟩

end ThreeBody.Space
