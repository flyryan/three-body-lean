import LineLaunchTangent

/-! An Euler ratio on both the position and velocity columns defines a differential ideal at every energy. -/
namespace Three.LineLaunch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial LineShape LineOrbit Filter Topology
variable {m : Data} {h : ℝ} {r b : Snapshot} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {t : ℝ} {ℓ : V ℝ}


def locus (t : ℝ) : Set State :=
  {z | regular z ∧ y z.1 = t • x z.1 ∧ y z.2 = t • x z.2}

lemma same_force {q : Triple} (c : central m t) (k : y q.pair = t • x q.pair) :
    y (m.acceleration q).pair = t • x (m.acceleration q).pair := by
  obtain ⟨a,b⟩ := direct m k
  rw [a,b,c.2.2,smul_smul,mul_left_comm]

lemma force {a : State} (c : central m t) (k : a∈locus t) :
    y (m.drift a).2 = t • x (m.drift a).2 := by
  have e := m.body_pair a.1
  have v : (m.body a.1).apart := (m.body a.1).admissible.mp (by rw [e]; exact k.1)
  have d := m.actual_force v a.2
  rw [e,Prod.mk.eta] at d
  rw [d]
  exact same_force c (by rw [e]; exact k.2.1)

lemma add {a b : Point} (i : y a=t • x a) (j : y b=t • x b) (u : ℝ) :
    y (a+u • b)=t • x (a+u • b) := by
  change y a+u • y b=t • (x a+u • x b)
  rw [i,j,smul_add,smul_comm u t]

theorem kept (c : central m t) : m.Invariant (Vanish (locus t)) := by
  apply invariant (S:=locus t) (fun _ j => j.1)
  intro a j
  have l : ContinuousAt (fun u : ℝ => a+u • m.drift a) 0 := by fun_prop
  have w : regular (a+(0:ℝ) • m.drift a) := by simpa using j.1
  filter_upwards [l.eventually (open_regular w)] with u k
  exact ⟨k,add j.2.1 j.2.2 u, add j.2.2 (force c j) u⟩

end
end Three.LineLaunch
