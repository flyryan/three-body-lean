import SampledRead

/-! A single launch time with many clock speeds. The common parameter domain is open and connected. -/
namespace Three.Sampled
noncomputable section
open RealPhase RealPhase.Data MvPolynomial Filter Topology Set
variable {n : ℕ} {I : Set ℝ} {p v : ℝ → Triple} {s t : ℝ} {m : Data} {c : Fin n → ℝ}

def times (I : Set ℝ) (s : ℝ) (c : Fin n → ℝ) : Set ℝ :=
  {r | ∀ i, s+c i*r ∈ I}

lemma zero_mem (a : s∈I) (c : Fin n → ℝ) : 0∈times I s c :=
  fun i => by simpa

lemma times_open (o : IsOpen I) : IsOpen (times I s c) := by
  apply isOpen_iff_mem_nhds.mpr
  intro t u
  apply eventually_all.mpr
  intro i
  exact (show ContinuousAt (fun r => s+c i*r) t by fun_prop) (o.mem_nhds (u i))

lemma times_interval (e : IsPreconnected I) : IsPreconnected (times I s c) := by
  apply Convex.isPreconnected
  intro x p y q a b h k z i
  have r := e.convex (p i) (q i) h k z
  simp only [smul_eq_mul] at r ⊢
  rw [show s + c i*(a*x+b*y) = a*(s+c i*x) + b*(s+c i*y) by linear_combination -s*z]
  exact r

def readings (p v : ℝ → Triple) (s : ℝ) (c : Fin n → ℝ) (t : ℝ) : Fin n → Snapshot :=
  fun i => (p (s+c i*t),v (s+c i*t))

def watch (p v : ℝ → Triple) (s : ℝ) (c : Fin n → ℝ) (t : ℝ) : Poly n →+* ℝ :=
  point t (readings p v s c t)

lemma origin (p v : ℝ → Triple) (s : ℝ) (c : Fin n → ℝ) :
    watch p v s c 0=point (n:=n) 0 (fun _ => (p s,v s)) := by
  unfold watch
  congr 1
  funext i
  simp [readings]

end
end Three.Sampled
