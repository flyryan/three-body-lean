import ImpulseBridgeFinal

/-! A polynomial sufficient condition and coordinates on two edges. -/
namespace Three.ImpulseSieve
noncomputable section
open RealPhase hiding State
open Filter Topology ImpulseGeometry ImpulseBridge
variable {q v : Point} {e f : Edge} {x y w n : V ℝ} {c : ℝ}

/-- The normal to the two relative velocities. -/
def pole (v : Point) := edgeAt v .x ×₃ edgeAt v .y

def norm2 (x : V ℝ) := x ⋆₃ x
def numer (n x w : V ℝ) := ((n ×₃ x) ⋆₃ w)^2
def denom (n x w : V ℝ) := norm2 x * (n ⋆₃ w)^2
def contrast (n x y a b : V ℝ) :=
  numer n x a * denom n y b - numer n y b * denom n x a

def area (q v : Point) (e : Edge) := pole v ⋆₃ edgeAt q e
def speed (v : Point) (e : Edge) := norm2 (edgeAt v e)
def gap (q v : Point) (e f : Edge) :=
  contrast (pole v) (edgeAt v e) (edgeAt v f) (edgeAt q e) (edgeAt q f)

/-- Polynomial tests independent of all three masses. -/
structure Pass (q v : Point) : Prop where
  above : ∀ e, area q v e ≠ 0
  unequal : ∀ e f, e ≠ f → speed v e ≠ speed v f
  some_gap : ∀ e f, e ≠ f → gap q v e f ≠ 0

lemma Pass.nonzero (h : Pass q v) : pole v ≠ 0 := by
  intro z
  apply h.above .x
  rw [area,z,zero_dot]

lemma Pass.moves (h : Pass q v) (e : Edge) : edgeAt v e ≠ 0 :=
  velocity_edges h.nonzero e

lemma pole_perp (v : Point) (e : Edge) : pole v ⋆₃ edgeAt v e = 0 := by
  cases e
  · exact cross_dot_l _ _
  · exact cross_dot_r _ _
  · rw [at_z, dot_add, pole, cross_dot_l, cross_dot_r, add_zero]

lemma pole_pair (h : e≠f) (v : Point) :
    pole v = edgeAt v e ×₃ edgeAt v f ∨ pole v = -(edgeAt v e ×₃ edgeAt v f) := by
  have a := cross_flip (edgeAt v .y) (edgeAt v .x)
  cases e <;> cases f <;> first
    | exact False.elim (h rfl)
    | (simp only [pole,at_z,cross_sum,sum_cross,cross_self,a,add_zero,zero_add,neg_neg]; tauto)

lemma prescribe (h : e≠f) (x y : V ℝ) :
    ∃ v : Point, edgeAt v e = x ∧ edgeAt v f = y := by
  cases e <;> cases f
  · exact False.elim (h rfl)
  · exact ⟨pack x y,ImpulseGeometry.left _ _,ImpulseGeometry.right _ _⟩
  · exact ⟨pack x (y-x),ImpulseGeometry.left _ _,by rw [at_z,ImpulseGeometry.left,ImpulseGeometry.right]; abel⟩
  · exact ⟨pack y x,ImpulseGeometry.right _ _,ImpulseGeometry.left _ _⟩
  · exact False.elim (h rfl)
  · exact ⟨pack (y-x) x,ImpulseGeometry.right _ _,by rw [at_z,ImpulseGeometry.left,ImpulseGeometry.right]; abel⟩
  · exact ⟨pack y (x-y),by rw [at_z,ImpulseGeometry.left,ImpulseGeometry.right]; abel,ImpulseGeometry.left _ _⟩
  · exact ⟨pack (x-y) y,by rw [at_z,ImpulseGeometry.left,ImpulseGeometry.right]; abel,ImpulseGeometry.right _ _⟩
  · exact False.elim (h rfl)

end
end Three.ImpulseSieve
