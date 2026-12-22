import ImpulseGeometryKernel

/-! Derivatives of speed and its reciprocal along a free line. -/
namespace Three.ImpulseGeometry
noncomputable section
open RealPhase Filter Topology
variable {q v w u a b : V ℝ} {x y : Point} {α β γ : ℝ}
variable {p : State} {i : Fin 8 → ℝ} {A : Point → Point} {e : Edge} {c : Edge → ℝ}

lemma line (x q : Point) : HasDerivAt (fun t : ℝ => x + t • q) q 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const q).const_add x

lemma edge_path {f : ℝ → Point} (u : HasDerivAt f x 0) (e : Edge) :
    HasDerivAt (fun t => edgeAt (f t) e) (edgeAt x e) 0 := by
  have l : HasDerivAt (fun t => edgeAt (f t) .x) (edgeAt x .x) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    simp only [at_x]
    exact hasDerivAt_pi.mp u (Sum.inl i)
  have r : HasDerivAt (fun t => edgeAt (f t) .y) (edgeAt x .y) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    simp only [at_y]
    exact hasDerivAt_pi.mp u (Sum.inr i)
  cases e with
  | x => exact l
  | y => exact r
  | z => simpa only [at_z] using l.fun_add r

variable {f g : ℝ → V ℝ}

lemma dot_rate (a : HasDerivAt f v 0) (b : HasDerivAt g w 0) :
    HasDerivAt (fun t => (f t) ⋆₃ (g t)) (v ⋆₃ g 0 + f 0 ⋆₃ w) 0 := by
  have d (i : Fin 3) := (hasDerivAt_pi.mp a i).mul (hasDerivAt_pi.mp b i)
  convert! ((d 0).add (d 1)).add (d 2) using 1
  simp only [dot3]
  ring

lemma speed_rate (a : HasDerivAt f v 0) (n : f 0 ≠ 0) (g : α ≠ 0)
    (b : HasDerivAt (fun t => α / len (f t)) 0 0) : f 0 ⋆₃ v = 0 := by
  have w := self_ne n
  have z := (length_pos_iff _).mpr n
  have l := (dot_rate a a).sqrt w
  have d := ((hasDerivAt_const (0:ℝ) α).div l z).unique b
  rw [dot_comm v] at d
  unfold len at z
  simpa [z,g,div_eq_zero_iff,add_self_eq_zero] using d

end
end Three.ImpulseGeometry
