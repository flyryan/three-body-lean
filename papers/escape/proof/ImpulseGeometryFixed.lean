import ImpulseGeometryRate

/-! When the velocity variation vanishes the acceleration in velocity space stays fixed on the entire line. -/
namespace Three.ImpulseGeometry
noncomputable section
open RealPhase Filter Topology
variable {q v w u a b : V ℝ} {x y : Point} {α β γ : ℝ}
variable {p : State} {i : Fin 8 → ℝ} {A : Point → Point} {e : Edge} {c : Edge → ℝ}

def advance (p : State) (x : Point) (t : ℝ) : State := (p.1 + t • x,p.2)

lemma initial (p : State) (x : Point) : advance p x 0 = p := by simp [advance]

lemma normal_rate {f : ℝ → V ℝ} (a : HasDerivAt f u 0) (v : V ℝ) :
    HasDerivAt (fun t => normal v (f t)) (normal v u) 0 := by
  have d := dot_rate (hasDerivAt_const (0:ℝ) v) a
  rw [zero_dot,zero_add] at d
  exact a.sub ((d.div_const _).smul_const _)

lemma B_rate (p : State) (x : Point) (e : Edge) :
    HasDerivAt (fun t => B e (advance p x t)) (normal (edgeAt p.2 e) (edgeAt x e)) 0 :=
  normal_rate (edge_path (line p.1 x) e) (edgeAt p.2 e)

lemma read_position (v0 : edgeAt p.2 e ≠ 0) (h : 0 < height A e p)
    (d : HasDerivAt (fun t => shift A e (advance p x t)) 0 0)
    (r : HasDerivAt (fun t => height A e (advance p x t)) 0 0) :
    ∃ l : ℝ, edgeAt x e = l • edgeAt p.2 e := by
  apply detect v0 h
  · have b := dot_rate (B_rate p x e) (hasDerivAt_const (0:ℝ) (D A e p))
    rw [dot_zero,add_zero] at b
    have t := (b.div_const (D A e p ⋆₃ D A e p)).unique d
    exact (div_eq_zero_iff.mp t).resolve_right (high h).1
  · have b := dot_rate (B_rate p x e) (B_rate p x e)
    have t := ((b.div_const (D A e p ⋆₃ D A e p)).sub (d.pow 2)).unique r
    simp only [mul_zero,sub_zero,initial] at t
    have s := (div_eq_zero_iff.mp t).resolve_right (high h).1
    rw [dot_comm (B e p),add_self_eq_zero] at s
    exact s

end
end Three.ImpulseGeometry
