import LaunchChartInverse

/-! In these charts an offset shift really gives a move of physical orbits. -/
namespace Three.LaunchChart
noncomputable section
open RealPhase PathForce TailKernel TailChart TailFlight TailPair Filter Topology
variable {m : Data} {σ k d ν : ℝ} {x y p : State} {H : Track}


def shiftBy (m : Data) (l : ℝ) (x : State) : State :=
  (x.1 + l • A m x.2,x.2)

theorem shift_zero (m : Data) (x : State) : shiftBy m 0 x=x := by simp [shiftBy]

theorem shift_add (m : Data) (l t : ℝ) (x : State) :
    shiftBy m l (shiftBy m t x) = shiftBy m (t+l) x := by
  simp [shiftBy,add_smul,add_assoc]

def launch (m : Data) (d ν : ℝ) (x : State) : Snapshot := bodies m (stretch d ν x)

theorem move {C D : State} {l : ℝ} (s : σ^2=1) (e : Scales m k d ν)
    (a : Realizes m σ (k,x) C) (b : Realizes m σ (k,shiftBy m l x) D) :
    EndShift.move m (launch m d ν (x+k • C)) (launch m d ν (shiftBy m l x+k • D)) := by
  obtain ⟨H,u,rfl⟩ := a
  obtain ⟨H',v,rfl⟩ := b
  have t : top σ (shiftBy m l x) = top σ x := rfl
  have q : base σ (shiftBy m l x) = base σ x + (l*σ) • A m (top σ x) := by
    rw [oriented s,smul_smul,mul_assoc,←sq,s,mul_one]
    unfold base
    rw [t]
    change x.1+l • A m x.2-(4:ℝ) • top σ x = _
    abel
  change EndShift.move m (launch m d ν (x+k • correction m σ x H))
    (launch m d ν (shiftBy m l x + k • correction m σ (shiftBy m l x) H'))
  rw [← entry_eq s,← entry_eq s]
  exact TailPair.translate (a:=top σ x) (b:=base σ x) (c:=base σ (shiftBy m l x))
    u v e s (l*σ) q

theorem Portal.points (h : Portal m σ x) :
    ∀ᶠ z in 𝓝 ((0,x) : Bundle), Realizes m σ (z.1,h.W z) (h.c (z.1,h.W z)) ∧
      h.W z + z.1 • h.c (z.1,h.W z)=z.2 := by
  have t : Tendsto (fun z : Bundle => (z.1,h.W z)) (𝓝 (0,x)) (𝓝 (0,x)) := by
    have v := (analyticAt_fst.prod h.anaW).continuousAt.tendsto
    simpa only [h.W0] using v
  exact (t.eventually h.realization).and h.right

end
end Three.LaunchChart
