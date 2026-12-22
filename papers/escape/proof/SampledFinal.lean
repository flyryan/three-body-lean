import SampledDiagonal

/-! Continuation on a real orbit and transfer to a whole physical level for any prescribed rates. -/
namespace Three.Sampled
noncomputable section
open RealPhase RealPhase.Data MvPolynomial Filter Topology Set
variable {n : ℕ} {I : Set ℝ} {p v : ℝ → Triple} {s t : ℝ} {m : Data} {c : Fin n → ℝ}

variable {f : Poly n}

theorem criterion (a : m.CartesianMotion I p v) (j : s∈I) :
    holds m c f (p s,v s) ↔ ∀ t∈times I s c, watch p v s c t f=0 := by
  unfold holds
  rw [← origin p v s c]
  exact JetPath.flat_iff (follows a s c) (times_open a.op) (times_interval a.interval)
    (zero_mem j c)

theorem from_germ (a : m.CartesianMotion I p v) (j : s∈I)
    (k : t∈times I s c) (g : ∀ᶠ u in 𝓝 t, watch p v s c u f=0) :
    holds m c f (p s,v s) :=
  (criterion a j).mpr ((JetPath.germ (follows a s c) (times_open a.op)
    (times_interval a.interval) k).mp g)

theorem transfer {S : Set Snapshot} {h : ℝ} {ℓ : V ℝ} (u : S ⊆ m.shell h ℓ)
    (d : Patch.family S) (b : ∀ z∈S, holds m c f z)
    (a : m.CartesianMotion I p v) (j : s∈I) (e : (p s,v s)∈m.shell h ℓ)
    (k : t∈times I s c) : watch p v s c t f=0 :=
  (criterion a j).mp (extend u d b _ e) _ k

end
end Three.Sampled
