import TraceLine

/-! If the area and its first derivative vanish at zero angular
momentum, the motion is confined to one fixed line. This costs
at least nine independent equations on the ordinary arc. -/
namespace Three.RealPhase.Data.Trace
noncomputable section
open Restriction Symmetry
variable {m : Data} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {r : Snapshot} {h : ℝ}

theorem line_cost (k : r∈m.shell h 0) (z : area r=0)
    (d : observe (relative r) ∘ (m.derivative ∘ normalXY)=0) :
    9≤(cartEquations (hull m r)).height := by
  let x := r.1.b-r.1.a
  have y : x≠0 := sub_ne_zero.mpr k.1.1.1.symm
  obtain ⟨n,v,l⟩ := perpendicular x
  have w := orthogonal_cross y v ((dot_comm _ _).trans l)
  have g := keep_plane k.1 (line_state k z d l)
  have b := keep_plane k.1 (line_state k z d (cross_dot_l x n))
  obtain ⟨D,a⟩ := m.spin (x ×₃ n)
  apply plane_rotation_cost (level k) (cart_prime k) (persistent m r) w b a
  intro u
  have e : Xcol∈columns := by simp [columns,Xcol]
  have f : Frame.dot n Xcol∈equationsOf (hull m r) := by
    rintro _ ⟨s,j,rfl⟩
    exact (Frame.plane_columns j.1).mp (g s j) _ e
  have q := u _ f _ (Set.mem_image_of_mem _ (seed k.1))
  rw [a.read_turn k.1 (a.turns _ e),(Tilt.read_pair k.1).1,dot_comm,←dot_cycle] at q
  exact (norm_positive w).ne' q

variable (c : m.CartesianMotion I p v) (j : s∈I)
include c j

theorem arc_line (l : m.angular (p s) (v s)=0)
    (a : ∀ t∈I, area (p t,v t)=0) : 9≤(cartEquations (arc I p v)).height := by
  have k : (p s,v s)∈m.shell (m.energy (p s) (v s)) 0 := ⟨valid c _ (holds j),rfl,l⟩
  rw [(same_equations c j).1]
  refine line_cost k (a _ j) ?_
  funext i
  have b : normalXY i∈equationsOf (arc I p v) :=
    on_arc.mpr (fun t w => congrFun ((read_area (valid c _ (holds w))).trans (a _ w)) i)
  exact on_arc.mp (stable c _ b) _ j

theorem arc_triangle (l : m.angular (p s) (v s)=0)
    (t : (cartEquations (arc I p v)).height≤8) :
    ∃ r∈arc I p v, area r≠0 := by
  by_contra! g
  have b := (arc_line c j l (fun _ k => g _ (holds k))).trans t
  norm_num at b

theorem arc_rotation (l : m.angular (p s) (v s)=0)
    (t : (cartEquations (arc I p v)).height≤8)
    {n : V ℝ} {D : Phase → Phase} (a : m.Spin n D) (w : n≠0)
    (g : Frame.inPlane n (p s,v s)) : Maintains D (equationsOf (arc I p v)) := by
  have k : (p s,v s)∈m.shell (m.energy (p s) (v s)) 0 := ⟨valid c _ (holds j),rfl,l⟩
  rw [(same_equations c j).1] at t
  rw [exact_ideal c j,←equations k.1]
  by_contra e
  have v := (plane_rotation_cost (level k) (cart_prime k) (persistent m _) w (keep_plane k.1 g)
    a e).trans t
  norm_num at v

end
end Three.RealPhase.Data.Trace
