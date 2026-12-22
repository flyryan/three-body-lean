import ExitOffsetProjection

/-! One choice of units gives the prescribed slopes and transverse intercepts. -/
namespace Three.ExitOffset
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane SpanSpace ImpulseSieve RealPhase.Data RealPhase.Data.Restriction ExitMirror Set ExitNormal
variable {n : V ℝ} {v q b : Point} {m : Data} {g s t : ℝ} {H : Track}
  {h : Params → Track} {I : Set ℝ} {z : ℝ → State} {d : ℝ} {x : State} {r : Snapshot}


def hits (m : Data) (v b : Point) (I : Set ℝ) (z : ℝ→ State) :=
  m.Motion I z ∧ Ici (0:ℝ)⊆I ∧ ExitSpeed.flight v z ∧
  Tendsto (fun t=>(z t).2) atTop (𝓝 v) ∧
  Tendsto (fun t=>normal v (z t).1) atTop (𝓝 (normal v b))

theorem attain (m : Data) (a : Apart v) (b : Point) :
    ∃ I z, hits m v b I z ∧
      (pole v≠0 → ∀ t∈I,(∃ n : V ℝ,n≠0 ∧ lies n (z t)) ↔ normal v b=0) := by
  obtain ⟨k,d,w,r,l⟩:= choose m a b
  have y : (1:ℝ)^2=1:=one_pow _
  have c := TailFlight.ordinary l r y
  have h : Ici (0:ℝ) ⊆ times 1 d 1 := by
    intro t u
    simpa only [one_mul] using r.ray y t u
  refine ⟨_,_,⟨c,h,ExitWitness.limit l r,?_,physical l r⟩,?_⟩
  · simpa only [one_mul,one_smul] using TailFlight.velocity v (d⁻¹ • b) w r y
  intro p t i
  have o := h (show (0:ℝ)∈Ici 0 by simp)
  have z := classified l r p
  rw [map_smul,(smul_right_injective Point (inv_ne_zero r.distance.ne')).eq_iff,
    ←normal_zero_iff] at z
  rw [← z]
  constructor
  · rintro ⟨n,j,w⟩
    exact ⟨n,j,propagate c i o j w⟩
  · rintro ⟨n,j,w⟩
    exact ⟨n,j,propagate c o i j w⟩

end
end Three.ExitOffset
