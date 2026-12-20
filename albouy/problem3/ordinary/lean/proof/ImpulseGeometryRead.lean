import ImplicitAnalyticFinal

/-! The three edge readings for a free line and the elementary transverse projection. -/
namespace Three.ImpulseGeometry
noncomputable section
open RealPhase Filter Topology
variable {q v w u a b : V ℝ} {x y : Point} {α β γ : ℝ}

/-- Relative positions and relative velocities, each with edges 12 and 23. -/
abbrev State := Point × Point

def normal (v q : V ℝ) := q - ((v ⋆₃ q)/(v ⋆₃ v)) • v

def B (e : Edge) (p : State) := normal (edgeAt p.2 e) (edgeAt p.1 e)

def D (A : Point → Point) (e : Edge) (p : State) :=
  normal (edgeAt p.2 e) (edgeAt (A p.2) e)

def weight (c : Edge → ℝ) (e : Edge) (p : State) := c e / len (edgeAt p.2 e)

def shift (A : Point → Point) (e : Edge) (p : State) :=
  (B e p ⋆₃ D A e p) / (D A e p ⋆₃ D A e p)

def height (A : Point → Point) (e : Edge) (p : State) :=
  (B e p ⋆₃ B e p) / (D A e p ⋆₃ D A e p) - shift A e p ^ 2

lemma self_ne (h : v≠0) : v ⋆₃ v ≠ 0 := by
  intro e
  apply (length_pos_iff v).mpr h
  simp [len,e]

lemma transverse (h : v≠0) (q : V ℝ) : v ⋆₃ normal v q = 0 := by
  rw [normal,dot_sub,dot_mul,div_mul_cancel₀ _ (self_ne h),sub_self]

lemma left (x y : V ℝ) : edgeAt (pack x y) .x=x := funext fun _ => at_x _ _

lemma right (x y : V ℝ) : edgeAt (pack x y) .y=y := funext fun _ => at_y _ _

lemma from_edges {z : Point} (a : edgeAt z .x=0) (b : edgeAt z .y=0) : z=0 := by
  funext i
  cases i with
  | inl i => exact (at_x z i).symm.trans (congrFun a i)
  | inr i => exact (at_y z i).symm.trans (congrFun b i)

lemma independent (h : v ×₃ w ≠ 0) (e : α • v + β • w = 0) :
    α = 0 ∧ β = 0 := by
  have m := congrArg (fun u => u ×₃ w) e
  have n := congrArg (fun u => v ×₃ u) e
  simp only [sum_cross,scaled_cross,cross_self,smul_zero,add_zero,zero_cross] at m
  simp only [cross_sum,cross_scaled,cross_self,smul_zero,zero_add,cross_zero] at n
  exact ⟨(smul_eq_zero.mp m).resolve_right h, (smul_eq_zero.mp n).resolve_right h⟩

end
end Three.ImpulseGeometry
