import TailActionIntegrals

/-! Transport the outgoing equation at every parameter, including zero. -/
namespace Three.TailAction
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve
variable {m : Data} {T : Point →ₗ[ℝ] Point} {v q b : Point} {g s t : ℝ} {H : Track}


lemma rem (a : Good m T) (p : Apart v) (d : Safe (state v H)) (z : view H 0 = 0) :
    R m (T v) (moveBy T H)=moveBy T (R m v H) := by
  have f : ∀r : J,view (R m (T v) (moveBy T H)) r=T (view (R m v H) r) := by
    intro r
    by_cases e : (r:ℝ)=0
    · have i : r=0 := Subtype.ext e
      have w : view (moveBy T H) 0=0 := by rw [read,z,map_zero]
      rw [i,R_zero m _ w,R_zero m _ z,map_zero]
    have j := PathForce.value m (safe_promote p) d r
    have k := PathForce.value m (safe_promote (a.apart p)) (safe a d) r
    rw [←view_move,view_promote] at j k
    change A m (view (state v H) r)= A m v+(r:ℝ) • view (R m v H) r at j
    change A m (view (state (T v) (moveBy T H)) r)=
      A m (T v)+(r:ℝ) • view (R m (T v) (moveBy T H)) r at k
    rw [along,←a.force,j,map_add,a.force,map_smul] at k
    exact smul_right_injective Point e (add_left_cancel k.symm)
  funext i
  ext r
  exact congrFun (f r) i

theorem solution (a : Good m T) (p : Sol m g v b H) :
    Sol m g (T v) (T b) (moveBy T H) := by
  refine ⟨a.apart p.away,safe a p.safe,?_⟩
  have f (r : J) : view (moveBy T H) r =
      view (drive m g (T v) (T b) + g • L (R m (T v) (moveBy T H))) r := by
    rw [read,p.sample,view_add,drive_at,view_smul,rem a p.away p.safe p.at_zero,kernel]
    simp only [map_add,map_smul,a.force]
  funext i
  ext r
  exact congrFun (f r) i

end
end Three.TailAction
