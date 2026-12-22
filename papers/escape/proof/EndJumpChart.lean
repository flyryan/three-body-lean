import EndGeneratorFinal

/-! Changing the chart center for a finite shift at a fixed end. -/
namespace Three.EndJump
noncomputable section
open RealPhase PathForce TailChart TailFlight TailPair LaunchChart MassForm FreeTangent FreeImpulse EndGenerator Filter Topology
variable {m : Data} {σ s t k d ν : ℝ} {x y z p : State}


abbrev Args := ℝ × ℝ × State

def sourceAt (a : Args) : Bundle := (a.1,a.2.2)

def target (P : Portal m σ x) (a : Args) : Bundle :=
  (a.1,shiftBy m a.2.1 (P.W (sourceAt a)))

def jump (P : Portal m σ x) (Q : Portal m σ y) (a : Args) :=
  forward Q.c (target P a)

theorem source_at (a : Args) : AnalyticAt ℝ sourceAt a :=
  analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd)

theorem arrival (P : Portal m σ x) (s : ℝ) :
    target P (0,s,x)=(0,shiftBy m s x) := by simp [target,sourceAt,P.W0]

theorem target_at (P : Portal m σ x) (s : ℝ) (n : Apart x.2) :
    AnalyticAt ℝ (target P) (0,s,x) := by
  have u := P.anaW.comp_of_eq (source_at (0,s,x)) rfl
  have g : Apart ((P.W ∘ sourceAt) (0,s,x)).2 := by
    simp only [Function.comp_apply, sourceAt, P.W0]
    exact n
  have a : AnalyticAt ℝ (fun z : Args => z.2.1) (0,s,x) :=
    analyticAt_fst.comp analyticAt_snd
  exact analyticAt_fst.prod (shift_at m a u g)

theorem jump_at (P : Portal m σ x) (Q : Portal m σ y)
    (n : Apart x.2) (e : shiftBy m s x=y) : AnalyticAt ℝ (jump P Q) (0,s,x) :=
  (forward_at Q.anaC).comp_of_eq (target_at P s n) (by rw [arrival,e])

theorem jump_zero (P : Portal m σ x) (Q : Portal m σ y) (s : ℝ) :
    jump P Q (0,s,x)=shiftBy m s x := by rw [jump,arrival,forward_zero]

theorem jump_germ (P : Portal m σ x) (Q : Portal m σ y) (s : ℝ) :
    ∀ᶠ p in 𝓝 x, jump P Q (0,s,p)=shiftBy m s p := by
  have v : Tendsto (fun p => ((0,p) : Bundle)) (𝓝 x) (𝓝 (0,x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [v.eventually P.right] with p h
  change forward P.c (0,P.W (0,p))=p at h
  rw [forward_zero] at h
  simp only [jump,target,sourceAt,h,forward_zero]

end
end Three.EndJump
