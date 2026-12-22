import RateWitnessLever

/-! The common plane exists exactly at axial offset zero. -/
namespace Three.RateWitness
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap RateRigid RateShoot ExitPlane ImpulseSieve PathForce
variable {m : Data} {q v : Point} {Q U : Triple} {s t a d : ℝ} {n : V ℝ}


lemma test (h : Scalene v) (k : d≠0)
    (x : Q.pair=d • base v a) (u : U.pair=v) :
    (∃ n : V ℝ,n≠0 ∧ inPlane n (Q,U)) ↔ a=0 := by
  have f (n : V ℝ) : inPlane n (Q,U) ↔
      (arm v .x+a • pole v) ⋆₃ n=0 ∧ arm v .y ⋆₃ n=0 ∧
        edgeAt v .x ⋆₃ n=0 ∧ edgeAt v .y ⋆₃ n=0 := by
    simp only [inPlane,←Q.ex,←Q.ey,←U.ex,←U.ey,x,u,edge_smul,base,
      ImpulseGeometry.left,ImpulseGeometry.right,mul_dot,mul_eq_zero,or_iff_right k]
  constructor
  · rintro ⟨n,j,w⟩
    obtain ⟨z,_,b⟩:=(f n).mp w
    obtain ⟨t,g⟩:=ExitNormal.axis j ((ExitNormal.sides j).mpr b)
    have p : (arm v .x+a • pole v) ⋆₃ pole v=0 := by
      conv_lhs => rhs;rw [g]
      rw [dot_mul,z,mul_zero]
    rw [add_dot,side,zero_add,mul_dot,mul_eq_zero,
      or_iff_left (norm_positive h.open_area).ne'] at p
    exact p
  intro g
  refine ⟨_,h.open_area,(f _).mpr ⟨?_,side v _,(ExitNormal.sides h.open_area).mp
    (ExitNormal.fixed v)⟩⟩
  rw [g,zero_smul,add_zero,side]

theorem sharp_launch (m : Data) (h : Scalene v) (a : ℝ) :
    ∀ᶠ d : ℝ in atTop,escapes m (d • base v a) v ∧
      ∀ Q U : Triple,Q.pair=d • base v a → U.pair=v →
      instant Q U ∧ ((∃ n : V ℝ,n≠0 ∧ inPlane n (Q,U)) ↔ a=0) := by
  have u:=realization h a
  filter_upwards [large m (clear u h.apart) h,eventually_gt_atTop (0:ℝ)] with d w k
  exact ⟨w,fun _ _ x y=>⟨instant_at u k.ne' x y,test h k.ne' x y⟩⟩

end
end Three.RateWitness
