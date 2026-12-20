import EndJumpReach

/-! The local addition law across distinct chart centers at the same end. -/
namespace Three.EndJump
noncomputable section
open RealPhase PathForce TailChart TailFlight TailPair LaunchChart MassForm FreeTangent FreeImpulse EndGenerator Filter Topology
variable {m : Data} {σ s t k d ν : ℝ} {x y z p : State}


theorem step (P : Portal m σ x) (Q : Portal m σ y) (n : Apart x.2)
    (e : shiftBy m s x=y) :
    ∀ᶠ a in 𝓝 ((0,s,x) : Args),
      Q.W (a.1,jump P Q a)=shiftBy m a.2.1 (P.W (sourceAt a)) :=
  (target_limit P n e).eventually Q.left

theorem add_law (P : Portal m σ x) (Q : Portal m σ y) (R : Portal m σ z)
    (n : Apart x.2) (e : shiftBy m s x=y) :
    ∀ᶠ a in 𝓝 ((0,s,x) : Args), ∀ t : ℝ, jump Q R (a.1,t,jump P Q a) =
      jump P R (a.1,a.2.1+t,a.2.2) := by
  filter_upwards [step P Q n e] with a h t
  change forward R.c (a.1,shiftBy m t (Q.W (a.1,jump P Q a))) =
    forward R.c (a.1,shiftBy m (a.2.1+t) (P.W (sourceAt a)))
  rw [h,shift_add]

theorem stay (P : Portal m σ x) :
    ∀ᶠ z in 𝓝 ((0,x) : Bundle), jump P P (z.1,0,z.2)=z.2 := by
  filter_upwards [P.right] with z h
  change forward P.c (z.1,shiftBy m 0 (P.W z)) = z.2
  rw [shift_zero]
  exact h

theorem cancel (P : Portal m σ x) (Q : Portal m σ y)
    (n : Apart x.2) (e : shiftBy m s x=y) :
    ∀ᶠ z in 𝓝 ((0,x) : Bundle), jump Q P (z.1,-s,jump P Q (z.1,s,z.2))=z.2 := by
  have t : Tendsto (fun z : Bundle => ((z.1,s,z.2) : Args)) (𝓝 (0,x)) (𝓝 (0,s,x)) :=
    continuous_fst.continuousAt.tendsto.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds continuous_snd.continuousAt.tendsto)
  filter_upwards [stay P,t.eventually (add_law P Q P n e)] with z b h
  have d := h (-s)
  simpa only [add_neg_cancel,b] using d

theorem unwind (P : Portal m σ x) (Q : Portal m σ y)
    (n : Apart x.2) (t : ℝ) :
    ∀ᶠ a in 𝓝 ((0,0,x) : Args), jump P Q (a.1,t-a.2.1,EndGenerator.slide P a.1 a.2.1 a.2.2) =
      jump P Q (a.1,t,a.2.2) := by
  filter_upwards [add_law P P Q n (shift_zero m x)] with a h
  have k := h (t-a.2.1)
  rw [show a.2.1+(t-a.2.1)=t by ring] at k
  exact k

end
end Three.EndJump
