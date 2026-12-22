import ExitMirrorIntegrals

/-! Reflect the integral equation before using uniqueness near infinity. -/
namespace Three.ExitMirror
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane SpanSpace ImpulseSieve 
variable {n : V ℝ} {v q b : Point} {m : Data} {g s t : ℝ} {H : Track}
  {h : Params → Track}


lemma rem (n : V ℝ) (a : Apart v) (d : Safe (state v H)) (z : view H 0 = 0) :
    R m (turn n v) (reflect n H)=reflect n (R m v H) := by
  have f : ∀r : J,view (R m (turn n v) (reflect n H)) r=turn n (view (R m v H) r) := by
    intro r
    by_cases e : (r:ℝ)=0
    · have i : r=0 := Subtype.ext e
      have w : view (reflect n H) 0=0 := by rw [read,z,map_zero]
      rw [i,R_zero m _ w,R_zero m _ z,map_zero]
    have j := PathForce.value m (safe_promote a) d r
    have k := PathForce.value m (safe_promote (away n a)) (safe n d) r
    rw [←view_move,view_promote] at j k
    change A m (view (state v H) r)= A m v+(r:ℝ) • view (R m v H) r at j
    change A m (view (state (turn n v) (reflect n H)) r)=
      A m (turn n v)+(r:ℝ) • view (R m (turn n v) (reflect n H)) r at k
    rw [along,←force,j,map_add,force,map_smul] at k
    exact smul_right_injective Point e (add_left_cancel k.symm)
  funext i
  ext r
  exact congrFun (f r) i

theorem solution (n : V ℝ) (p : Sol m g v b H) :
    Sol m g (turn n v) (turn n b) (reflect n H) := by
  refine ⟨away n p.away,safe n p.safe,?_⟩
  have f (r : J) : view (reflect n H) r =
      view (drive m g (turn n v) (turn n b) +
        g • L (R m (turn n v) (reflect n H))) r := by
    rw [read,p.sample,view_add,drive_at,view_smul,rem n p.away p.safe p.at_zero,kernel]
    simp only [map_add,map_smul,force]
  funext i
  ext r
  exact congrFun (f r) i

end
end Three.ExitMirror
