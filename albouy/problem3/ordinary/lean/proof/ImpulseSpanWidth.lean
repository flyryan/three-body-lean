import ImpulseSpanSigned

/-! Exact height as a quotient of coordinates and signed acceleration factors. -/
namespace Three.ImpulseSpan
noncomputable section
open RealPhase hiding State
open Filter Topology ImpulseGeometry ImpulseBridge ImpulseSieve
variable {q v : Point} {e f : Edge} {m : Data} {u : ℝ}

lemma height_cross {x : State} {A : Point → Point} (g : D A e x ≠ 0) :
    height A e x =
    ((B e x ×₃ D A e x) ⋆₃ (B e x ×₃ D A e x)) / (D A e x ⋆₃ D A e x)^2 := by
  have t := self_ne g
  rw [height,shift,cross_sq]
  field_simp

lemma width (h : pole v ≠ 0) (g : torque m v e ≠ 0) (q : Point) :
    height (PathForce.A m) e (q,v) =
    speed v e * (area q v e)^2 / (load m v e)^2 := by
  have hn : norm2 (pole v) ≠ 0 := self_ne h
  have i : speed v e ≠ 0 := self_ne (velocity_edges h e)
  have j := proj_norm v q m e h
  have hd : D (PathForce.A m) e (q,v) ≠ 0 := by
    intro z
    dsimp only at j
    rw [z,zero_dot] at j
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ g) hn) i j.symm
  have eq := (two_forms (velocity_edges h e) (pole_perp v e) (edgeAt q e)
    (torque m v e / speed v e)).2
  rw [← form v q m e h] at eq
  rw [height_cross hd,proj_norm v q m e h]
  change ((normal (edgeAt v e) (edgeAt q e) ×₃ D (PathForce.A m) e (q,v)) ⋆₃
    (normal (edgeAt v e) (edgeAt q e) ×₃ D (PathForce.A m) e (q,v))) / _ = _
  rw [eq,load]
  change _ * (speed v e * (area q v e)^2) / _ = _
  field_simp

lemma load_ne (h : pole v ≠ 0) (g : torque m v e ≠ 0) : load m v e ≠ 0 :=
  mul_ne_zero g (self_ne h)

lemma positive_height (h : pole v ≠ 0) (g : torque m v e ≠ 0) (b : area q v e ≠ 0) :
    0 < height (PathForce.A m) e (q,v) := by
  rw [width h g]
  exact div_pos (positive (velocity_edges h e) b) (sq_pos_of_ne_zero (load_ne h g))

end
end Three.ImpulseSpan
