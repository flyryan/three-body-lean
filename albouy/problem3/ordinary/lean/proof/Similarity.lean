import LiftChange

/-! Linear similarities. Rotations act simultaneously on all spatial
vectors. The Kepler scaling weights are 2 for positions and −1 for
velocities. Changes of the scalar field are allowed separately. -/
namespace Three.RealPhase
noncomputable section

section Vectors
variable {A : Type} [CommRing A] {D : A → A} {a b : A} {ω x y : V A}

def turn (a : A) (ω x : V A) := a • x + ω ×₃ x
def Moves (D : A → A) (a : A) (ω x : V A) := D ∘ x=turn a ω x

lemma turn_add (a : A) (ω x y : V A) :
    turn a ω (x+y)=turn a ω x + turn a ω y := by
  rw [turn,turn,turn,smul_add,cross_sum,add_add_add_comm]
lemma orthogonal (x y : V A) : x ⋆₃ (y ×₃ x)=0 := (dot_comm _ _).trans (cross_dot_r _ _)

lemma Moves.add (h : Moves D a ω x) (d : Law D) (k : Moves D a ω y) :
    Moves D a ω (x+y) := by rw [Moves,dif_add d,turn_add,h,k]
lemma Moves.neg (h : Moves D a ω x) (d : Law D) : Moves D a ω (-x) := by
  unfold Moves
  have eq : -x=0-x := (zero_sub x).symm
  rw [eq,dif_sub d,dif_zero d,h]
  rw [turn,turn,smul_sub,cross_diff,smul_zero,cross_zero]
  simp [add_comm]
lemma Moves.scale (h : Moves D a ω x) (d : Law D) {r} (k : D r=0) :
    Moves D a ω (r • x) := by
  rw [Moves,dif_smul d,k,zero_smul,zero_add,h,turn,turn,smul_add,smul_comm r a,cross_scaled]
lemma Moves.product (h : Moves D a ω x) (d : Law D) {r} (k : D r=b*r) :
    Moves D (a+b) ω (r • x) := by
  rw [Moves,dif_smul d,k,h,turn,turn,smul_add,cross_scaled]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
lemma Moves.dot (h : Moves D a ω x) (d : Law D) (k : Moves D b ω y) :
    D (x ⋆₃ y)=(a+b)*(x ⋆₃ y) := by
  rw [dif_dot d,h,k,turn,turn,add_dot,dot_add,mul_dot,dot_mul]
  simp [dot3,cross]
  ring
lemma Moves.wedge (h : Moves D a ω x) (d : Law D) (k : Moves D b ω y) :
    Moves D (a+b) ω (x ×₃ y) := by
  rw [Moves,dif_cross d,h,k,turn,turn,turn]
  funext i
  fin_cases i <;> simp [cross] <;> ring

lemma turn_dif (d : Law D) (c : D a=0) (u : D ∘ ω=0) :
    D ∘ turn a ω x=turn a ω (D ∘ x) := by
  rw [turn,dif_add d,dif_smul d,dif_cross d,c,u,zero_smul,zero_cross,zero_add,zero_add];rfl
end Vectors

def moveSides (s : Phase) (ω : V Phase) (q : Idx → Phase) :=
  pack (turn s ω (sides q .x)) (turn s ω (sides q .y))
lemma move_eq (s : Phase) (ω : V Phase) (q : Idx → Phase) (e) :
    sides (moveSides s ω q) e=turn s ω (sides q e) := by
  cases e
  · rfl
  · rfl
  · exact (turn_add _ _ _ _).symm

lemma dif_sides {D : Phase → Phase} (d : Law D) (q : Idx → Phase) (e) :
    D ∘ sides q e=sides (D ∘ q) e := by
  cases e
  · rfl
  · rfl
  · exact dif_add d _ _

structure Similar (δ : ℝ → ℝ) (s t : Phase) (ω : V Phase) (D : Phase → Phase) : Prop where
  law : Law D
  real (a) : D (sc a)=sc (δ a)
  moves_q (e) : Moves D s ω (edgeP e)
  moves_v (e) : Moves D t ω (edgeV e)
  length (e) : D (rootVar e)=s*rootVar e

theorem similar_exists {δ} (d : Law δ) (s t : Phase) (ω : V Phase) :
    ∃ D, Similar δ s t ω D := by
  let r (e) := s*rootVar e
  have eq (e) : rootVar e*r e=edgeP e ⋆₃ sides (moveSides s ω position) e := by
    rw [move_eq,position_edge,turn,dot_add,dot_mul,orthogonal,←root_square]
    unfold r;ring
  obtain ⟨D,k⟩ := realize_action d _ (moveSides t ω velocity) _ eq
  refine ⟨D,k.law,k.real,?_,?_,k.root⟩
  · intro e
    rw [Moves,←position_edge,dif_sides k.law,show D ∘ position=_ from funext k.coord,move_eq]
  · intro e
    rw [Moves,←speed_edge,dif_sides k.law,show D ∘ velocity=_ from funext k.speed,move_eq]

#print axioms similar_exists
end
end Three.RealPhase
