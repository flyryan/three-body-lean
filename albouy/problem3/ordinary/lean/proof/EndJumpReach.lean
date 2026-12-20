import EndJumpChart

/-! Every chart change in the prescribed neighborhood is a physical move in the same units. -/
namespace Three.EndJump
noncomputable section
open RealPhase PathForce TailChart TailFlight TailPair LaunchChart MassForm FreeTangent FreeImpulse EndGenerator Filter Topology
variable {m : Data} {σ s t k d ν : ℝ} {x y z p : State}


def Reach (m : Data) (k : ℝ) (x y : State) :=
  ∀ d ν, Scales m k d ν → Relation.EqvGen (EndShift.move m) (launch m d ν x) (launch m d ν y)

theorem Reach.refl (m : Data) (k : ℝ) (x : State) : Reach m k x x :=
  fun _ _ _ => .refl _

theorem Reach.trans (r : Reach m k x y) (t : Reach m k y z) : Reach m k x z :=
  fun d ν e => .trans _ _ _ (r d ν e) (t d ν e)

theorem target_limit (P : Portal m σ x) (n : Apart x.2) (e : shiftBy m s x=y) :
    Tendsto (target P) (𝓝 ((0,s,x) : Args)) (𝓝 (0,y)) := by
  rw [←e,←arrival P]
  exact (target_at P s n).continuousAt

theorem direct (P : Portal m σ x) (Q : Portal m σ y) (w : σ^2=1)
    (n : Apart x.2) (e : shiftBy m s x=y) :
    ∀ᶠ a in 𝓝 ((0,s,x) : Args), ∀ d ν, Scales m a.1 d ν →
      EndShift.move m (launch m d ν a.2.2) (launch m d ν (jump P Q a)) := by
  have t := target_limit P n e
  filter_upwards [(source_at (0,s,x)).continuousAt.eventually P.points,
    t.eventually Q.realization] with a h r d ν g
  have u := LaunchChart.move (x:=P.W (sourceAt a)) (l:=a.2.1) w g h.1 r
  have hh := h.2
  change P.W (sourceAt a) + a.1 • P.c ((sourceAt a).1,P.W (sourceAt a)) = a.2.2 at hh
  rw [hh] at u
  exact u

theorem possible (P : Portal m σ x) (Q : Portal m σ y) (w : σ^2=1)
    (n : Apart x.2) (e : shiftBy m s x=y) :
    ∀ᶠ a in 𝓝 ((0,s,x) : Args), Reach m a.1 a.2.2 (jump P Q a) :=
  (direct P Q w n e).mono fun _ r d ν g => .rel _ _ (r d ν g)

end
end Three.EndJump
