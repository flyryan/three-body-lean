import TraceSeven

/-! Coplanarity of the whole state at zero angular momentum,
including an instant with all three positions on one line. -/
namespace Three.RealPhase.Data.Trace
noncomputable section
open Restriction
variable {m : Data} {r : Snapshot} {h : ℝ}

lemma coplanar {x y p q : V ℝ} (a : x≠0) (b : y≠0)
    (k : x ×₃ p + y ×₃ q=0) :
    ∃ n : V ℝ, n≠0 ∧ n ⋆₃ x=0 ∧ n ⋆₃ y=0 ∧ n ⋆₃ p=0 ∧ n ⋆₃ q=0 := by
  by_cases c : x ×₃ y=0
  · by_cases d : x ×₃ p=0
    · rw [d,zero_add] at k
      obtain ⟨n,v,u⟩ := perpendicular x
      obtain ⟨t,e⟩ := tilt_real a c
      obtain ⟨i,g⟩ := tilt_real a d
      obtain ⟨j,l⟩ := tilt_real b k
      have r : n ⋆₃ y=0 := by rw [e,dot_mul,u,mul_zero]
      exact ⟨n,v,u,r,by rw [g,dot_mul,u,mul_zero],by rw [l,dot_mul,r,mul_zero]⟩
    have z : y ×₃ q= -(x ×₃ p) := eq_neg_of_add_eq_zero_right k
    have f (w : V ℝ) (u : (y ×₃ q) ⋆₃ w=0) : (x ×₃ p) ⋆₃ w=0 := by
      rw [z] at u
      simp only [dot3,Pi.neg_apply] at u ⊢
      linear_combination -u
    exact ⟨_,d,cross_dot_l _ _,f _ (cross_dot_l _ _),cross_dot_r _ _,f _ (cross_dot_r _ _)⟩
  exact ⟨_,c,cross_dot_l _ _,cross_dot_r _ _,orthogonal_columns k⟩

theorem state_plane (k : r∈m.shell h 0) : ∃ n : V ℝ, n≠0 ∧ Frame.inPlane n r := by
  let φ := observe (relative r)
  have ang : φ ∘ m.L=0 := (read_angular k.1).trans k.2.2
  rw [L,map_addv,map_cross,map_cross] at ang
  have x : φ ∘ Xcol≠0 := (Tilt.read_pair k.1).1.trans_ne (sub_ne_zero.mpr k.1.1.1.symm)
  have y : φ ∘ Ycol≠0 := (Tilt.read_pair k.1).2.trans_ne (sub_ne_zero.mpr k.1.1.2.1.symm)
  obtain ⟨n,t,i,j,a,b⟩ := coplanar x y ang
  refine ⟨n,t,(Frame.plane_columns k.1).mpr ?_⟩
  intro v l
  rw [Frame.read_dot k.1]
  change n ⋆₃ (φ ∘ v)=0
  simp only [columns,Set.mem_insert_iff,Set.mem_singleton_iff] at l
  rcases l with rfl|rfl|rfl|rfl
  · exact i
  · exact j
  · rw [m.ve_one,map_subv,smap,smap,dot_sub,dot_mul,dot_mul,a,b,mul_zero,mul_zero,sub_zero]
  · rw [m.ve_two,map_subv,smap,smap,dot_sub,dot_mul,dot_mul,a,b,mul_zero,mul_zero,sub_zero]

lemma keep_plane {n : V ℝ} (a : m.Valid r) (v : Frame.inPlane n r) :
    ∀ x∈hull m r, Frame.inPlane n x := by
  have b : Frame.planeIdeal n≤RingHom.ker (observe (relative r)) :=
    ((Frame.plane_zero a n).mp v).2
  have g : Frame.planeIdeal n ≤ ideal m r := Symmetry.maximal m.law b (Frame.plane_stable m n)
  intro x k
  exact (Frame.plane_zero k.1 n).mpr ⟨x.1.admissible.mpr k.1.1,g.trans k.2⟩

theorem in_plane (k : r∈m.shell h 0) : onePlane (hull m r) := by
  obtain ⟨n,w,b⟩ := state_plane k
  exact ⟨n,w,keep_plane k.1 b⟩

end
end Three.RealPhase.Data.Trace
