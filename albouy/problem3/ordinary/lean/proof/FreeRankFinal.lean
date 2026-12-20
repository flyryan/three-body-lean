import FreeRankFlight

/-! Rational choices are dense at each fixed triple of distinct positions. -/
namespace Three.FreeRank
noncomputable section
open RealPhase PathForce TailKernel TailChart TailFlight TailPair LaunchChart ImpulseBridge Filter Topology
variable {m : Data} {s t : ℝ} {q v : Point} {p : State}


def RationalPoint (v : Point) := ∃ w : Idx → ℚ, ∀ i, (w i:ℝ)=v i

theorem rationals_dense : Dense {v : Point | RationalPoint v} := by
  have d : DenseRange (fun w : Idx → ℚ => fun i => (w i:ℝ)) :=
    DenseRange.piMap (f:=fun (_ : Idx) (a : ℚ) => (a:ℝ)) (fun _ => Rat.denseRange_cast)
  change Dense (Set.range (fun w : Idx → ℚ => fun i => (w i:ℝ))) at d
  refine Dense.mono ?_ d
  rintro _ ⟨w,rfl⟩
  exact ⟨w,fun i => rfl⟩

theorem plentiful {R : Point → Prop} (a : ImpulseSieve.Abundant R) :
    Dense {v : Point | RationalPoint v ∧ R v} := by
  obtain ⟨_,_,o,d,h⟩ := a
  refine Dense.mono ?_ (rationals_dense.inter_of_isOpen_right d o)
  rintro v ⟨a,b⟩
  exact ⟨a,h v b⟩

theorem rational_directions (h : Apart q) :
    Dense {v : Point | RationalPoint v ∧ ∀ m : Data, Eligible m (q,v)} :=
  plentiful (ImpulseSieve.at_positions h)

theorem rational_positions (h : ImpulseSieve.pole v ≠ 0)
    (a : ∀ e f, e ≠ f → ImpulseSieve.speed v e ≠ ImpulseSieve.speed v f) :
    Dense {q : Point | RationalPoint q ∧ ∀ m : Data, Eligible m (q,v)} :=
  plentiful (ImpulseSieve.at_velocities h a)

theorem rational_escape (h : Apart q) :
    Dense {v : Point | RationalPoint v ∧ ∀ m : Data, Eligible m (q,v) ∧
      ∀ᶠ n : ℕ in atTop, OpenFlight.Global m (launch m 1 n (q,v))} := by
  refine (rational_directions h).mono ?_
  intro v hv
  exact ⟨hv.1,fun m => ⟨hv.2 m,tendsto_natCast_atTop_atTop.eventually
    (fast m (clear (hv.2 m)) one_pos)⟩⟩

end
end Three.FreeRank
