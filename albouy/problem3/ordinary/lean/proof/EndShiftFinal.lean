import EndShiftSingle

/-! An all-degree test for a single physical motion or a finite list of observations. -/
namespace Three.EndShift
noncomputable section
open RealPhase RealPhase.Data Sampled MvPolynomial Filter Topology Set LogShear Real
variable {n : ℕ} {I J : Set ℝ} {p v q w : ℝ → Triple} {s t b σ : ℝ} {m : Data} {c : Fin n → ℝ} {f g u h : ℝ → ℝ} {r z : Snapshot}

variable {E : ℝ} {L : V ℝ}

theorem many (a : m.CartesianMotion I p v) (j : s∈I)
    (k : (p s,v s)∈m.shell E L) (d : Patch.family (reachable m (p s,v s)))
    (e : ∀ i, 0<c i) (o : StrictMono c) (w : t∈times I s c) {P : Sampled.Poly n}
    (g : ∀ᶠ u in 𝓝 t, watch p v s c u P=0) :
    Clocks.allValues (m.shell E L) P :=
  Clocks.ordinary (level k) d (sharing m _) a j (here _ _) e o w g

theorem recorded (a : m.CartesianMotion I p v) (j : s∈I) (k : (p s,v s)∈m.shell E L)
    {u : Patch.U} {F : Patch.U → Patch.W} {A : Patch.U →L[ℝ] Patch.W}
    (i : HasStrictFDerivAt F A u)
    (l : ∀ᶠ w in 𝓝 u, F w ∈ cartVars '' reachable m (p s,v s))
    (T : Patch.W →ₗ[ℝ] (Fin 12 → ℝ))
    (b : Patch.recorded (fun i => OffsetRank.project (T (A (Pi.single i 1)))))
    (e : ∀ i, 0<c i) (o : StrictMono c) (w : t∈times I s c) {P : Sampled.Poly n}
    (g : ∀ᶠ r in 𝓝 t, watch p v s c r P=0) :
    Clocks.allValues (m.shell E L) P :=
  many a j k (Patch.criterion i l T b) e o w g

end
end Three.EndShift
