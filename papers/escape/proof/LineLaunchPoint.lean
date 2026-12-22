import LineOrbitFinal

/-! A single line in the starting positions and rates keeps the whole algebraic hull on it. -/
namespace Three.LineLaunch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial LineShape LineOrbit Filter Topology
variable {m : Data} {h : ℝ} {r b : Snapshot} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {t : ℝ} {ℓ : V ℝ}


def AlongLine (r : Snapshot) :=
  area r = 0 ∧ x r.1.pair ×₃ x r.2.pair = 0 ∧ x r.1.pair ×₃ y r.2.pair = 0

theorem in_plane_of_line (a : m.Valid r) (u : AlongLine r) {n : V ℝ}
    (w : n ⋆₃ x r.1.pair=0) : Frame.inPlane n r := by
  obtain ⟨i,j⟩ := tilt_real (x_ne a) (show x r.1.pair ×₃ y r.1.pair=0 from u.1)
  obtain ⟨k,l⟩ := tilt_real (x_ne a) u.2.1
  obtain ⟨p,q⟩ := tilt_real (x_ne a) u.2.2
  change x r.1.pair ⋆₃ n=0 ∧ y r.1.pair ⋆₃ n=0 ∧
    x r.2.pair ⋆₃ n=0 ∧ y r.2.pair ⋆₃ n=0
  rw [j,l,q,mul_dot,mul_dot,mul_dot,dot_comm _ n,w]
  simp

lemma along {x₀ e : V ℝ} (v : x₀≠0) (d : ∀ n : V ℝ, n ⋆₃ x₀=0 → e ⋆₃ n=0) :
    ∃ w : ℝ, e=w • x₀ := by
  apply tilt_real v
  funext i
  change (x₀ ×₃ e) i = 0
  rw [←dot_unit (x₀ ×₃ e) i,cycle_dot,←dot_cycle]
  exact d (unit i ×₃ x₀) (cross_dot_r _ _)

lemma straight (a : m.Valid r) (u : AlongLine r) : Straight (hull m r) := by
  intro b j
  have w (n : V ℝ) (k : n ⋆₃ x r.1.pair=0) : Frame.inPlane n b :=
    keep_plane a (in_plane_of_line a u k) _ j
  obtain ⟨i,p⟩ := along (x_ne a) (e:=x b.1.pair) (fun n k => (w n k).1)
  obtain ⟨l,q⟩ := along (x_ne a) (e:=y b.1.pair) (fun n k => (w n k).2.1)
  change x b.1.pair ×₃ y b.1.pair=0
  rw [p,q,scaled_cross,cross_scaled,cross_self,smul_zero,smul_zero]

end
end Three.LineLaunch
