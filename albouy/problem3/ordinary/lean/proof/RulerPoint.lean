import AxialFinal

/-! Relative differences on a line. One of the choices of base avoids a zero height vector even at a collinear state. -/
namespace Three.Ruler
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}


def x {A : Type} (q : Idx → A) : V A := q ∘ Sum.inl
def y {A : Type} (q : Idx → A) : V A := q ∘ Sum.inr

def Straight (S : Set Snapshot) := ∀ r∈S, area r=0
def Fixed (S : Set Snapshot) :=
  ∀ r∈S, area r=0 ∧ x r.1.pair ×₃ x r.2.pair=0 ∧ x r.1.pair ×₃ y r.2.pair=0

lemma x_ne (v : m.Valid r) : x r.1.pair≠0 := base_ne v .x

lemma selected (v : m.Valid r) : ∃ t, ∀ j, axis t j r.1.pair≠0 := by
  by_cases z : H .z r.1.pair=0
  · refine ⟨.x,?_⟩
    rintro (_|_)
    · exact base_ne v .x
    change x r.1.pair-y r.1.pair=0 at z
    change x r.1.pair+y r.1.pair+y r.1.pair≠0
    rw [←sub_eq_zero.mp z]
    intro u
    apply x_ne v
    funext i
    have w := congrFun u i
    simp only [Pi.add_apply,Pi.zero_apply] at w ⊢
    linear_combination w/3
  refine ⟨.z,?_⟩
  rintro (_|_)
  · exact base_ne v .z
  exact z

lemma axes {q u : Point} (v : x q≠0) (k : x q ×₃ y q=0) (a : x q ×₃ x u=0)
    (b : x q ×₃ y u=0) (t j) : axis t j q ×₃ axis t j u=0 := by
  obtain ⟨c,d⟩ := tilt_real v k
  have w : y q ×₃ x u=0 := by rw [d,scaled_cross,a,smul_zero]
  have l : y q ×₃ y u=0 := by rw [d,scaled_cross,b,smul_zero]
  change (q ∘ Sum.inr) ×₃ (u ∘ Sum.inl)=0 at w
  change (q ∘ Sum.inr) ×₃ (u ∘ Sum.inr)=0 at l
  simp only [x,y] at a b
  cases t <;> cases j <;> simp only [Axial.axis,B,Axial.H,sides,Bool.false_eq_true,↓reduceIte,
    cross_sum,sum_cross,cross_diff,sub_cross,a,b,w,l,add_zero,sub_zero]

end
end Three.Ruler
