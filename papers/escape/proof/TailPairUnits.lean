import TailPairStates

/-! Reapply both physical scales and either sign of time. -/
namespace Three.TailPair
noncomputable section
open RealPhase TailKernel TailChart TailFlight PathForce Filter Topology
variable {m : Data} {a b : Point} {k T s : ℝ} {H : Track}

variable {H' : Track} {σ d ν : ℝ} {f g : ℝ → State}

def stretch (d c : ℝ) (z : State) : State := (d • z.1,c • z.2)

theorem Join.units (h : Join s f g) (c : ℝ) (a : 0<d) (w : 0<ν) :
    Join s (fun t => stretch d c (f ((ν/d)*t))) (fun t => stretch d c (g ((ν/d)*t))) := by
  have x := div_pos w a
  constructor
  · intro i
    exact (EndShift.pair.const s d).mul ((h.q i).clock x)
  · intro i
    exact (EndShift.pair.const s c).mul ((h.p i).clock x)
  · intro e
    simp only [stretch,dist_smul,abs_of_pos a]
    exact (EndShift.pair.const s d).mul ((h.length e).clock x)
  · intro e
    simp only [stretch,dist_smul,abs_of_pos a,mul_inv]
    exact (EndShift.pair.const s d⁻¹).mul ((h.recip e).clock x)

theorem joined (u : Sol m k a b H) (v : Sol m k a (alter m k a b s) H')
    (e : Scales m k d ν) (w : σ^2=1) :
    Join s (fun t => run m k a b H σ d ν (σ*t))
      (fun t => run m k a (alter m k a b s) H' σ d ν (σ*t)) := by
  simp_rw [end_run _ _ _ _ _ _ _ w]
  exact (common u v).units (σ*ν) e.distance e.speed

def scalar (z : State) : Symbols → ℝ
  | .inl i => z.1 i
  | .inr (.inl i) => z.2 i
  | .inr (.inr (.inl i)) => dist z.1 (ix i)
  | .inr (.inr (.inr i)) => (dist z.1 (ix i))⁻¹

theorem scalar_eq {z : State} (h : Apart z.1) (i : Symbols) :
    scalar z i = RealPhase.observe z (symbols i) := by
  rcases i with i | i | i | i <;>
    simp only [scalar,symbols,RealPhase.observe,sample_eq h,at_C,at_X,value_Q,value_ρ,value_inv]

theorem Join.scalar_pair (h : Join s f g) (a : ∀ᶠ t in atTop, Apart (f t).1)
    (b : ∀ᶠ t in atTop, Apart (g t).1) (i : Symbols) :
    EndShift.pair s (fun t => RealPhase.observe (f t) (symbols i))
      (fun t => RealPhase.observe (g t) (symbols i)) := by
  have k : EndShift.pair s (fun t => scalar (f t) i) (fun t => scalar (g t) i) := by
    rcases i with i | i | i | i
    · exact h.q i
    · exact h.p i
    · exact h.length (ix i)
    · exact h.recip (ix i)
  exact congr_pair k (a.mono fun _ d => scalar_eq d i) (b.mono fun _ d => scalar_eq d i)

end
end Three.TailPair
