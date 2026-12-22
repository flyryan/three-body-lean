import ClocksReduce

/-! Eliminate the common time parameter at every degree and every finite list of strictly increasing positive rates. -/
namespace Three.Clocks
noncomputable section
open RealPhase RealPhase.Data Sampled MvPolynomial Filter Topology Set
variable {n : ℕ} {I : Set ℝ} {p v : ℝ → Triple} {s t : ℝ} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}

theorem decouple (u : S ⊆ m.shell h ℓ) (d : Patch.family S) (b : share m S)
    {c : Fin n → ℝ} (e : ∀ i, 0<c i) (o : StrictMono c)
    {f : Sampled.Poly n} (k : r∈S) (a : holds m c f r) : allValues (m.shell h ℓ) f := by
  induction n generalizing r with
  | zero => exact empty_list (u k) a
  | succ n ih =>
    apply combine u d
    intro y j
    obtain ⟨p,q⟩ := later o
    exact ih p q j (reduce u d (b c e o f r k a) (u j))

theorem ordinary (u : S ⊆ m.shell h ℓ) (d : Patch.family S) (b : share m S)
    (g : m.CartesianMotion I p v) (j : s∈I) (k : (p s,v s)∈S)
    {c : Fin n → ℝ} (e : ∀ i, 0<c i) (o : StrictMono c)
    (w : t∈times I s c) {f : Sampled.Poly n}
    (a : ∀ᶠ r in 𝓝 t, watch p v s c r f=0) : allValues (m.shell h ℓ) f :=
  decouple u d b e o k (from_germ g j w a)

end
end Three.Clocks
