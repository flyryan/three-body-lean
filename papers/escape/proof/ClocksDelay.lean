import ClocksObserve

/-! Shift the common launch along a regular orbit and keep the earliest observation fixed. -/
namespace Three.Clocks
noncomputable section
open RealPhase RealPhase.Data Sampled MvPolynomial Filter Topology Set
variable {n : ℕ} {I : Set ℝ} {p v : ℝ → Triple} {s t : ℝ} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}

def delay (c : Fin (n+1) → ℝ) : Fin n → ℝ :=
  fun i => c i.succ - c 0

lemma later {c : Fin (n+1) → ℝ} (o : StrictMono c) :
    (∀ i, 0<delay c i) ∧ StrictMono (delay c) := by
  refine ⟨fun i => sub_pos.mpr (o (Fin.succ_pos i)),?_⟩
  intro i j u
  exact sub_lt_sub_right (o (Fin.succ_lt_succ_iff.mpr u)) _

lemma sample_times (c : Fin (n+1) → ℝ) (t : ℝ) (p v : ℝ → Triple) :
    readings p v (-c 0*t) c t =
      Fin.cons (p 0,v 0) (readings p v 0 (delay c) t) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [readings]
  | succ j =>
    simp only [readings,Fin.cons_succ,delay,zero_add]
    rw [show -c 0*t+c j.succ*t=(c j.succ-c 0)*t by ring]

lemma small_times (u : IsOpen I) (w : (0:ℝ)∈I) (c : Fin (n+1) → ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), -c 0*t ∈ I ∧ t ∈ times I (-c 0*t) c := by
  apply Eventually.and
  · exact (show ContinuousAt (fun x => -c 0*x) (0:ℝ) by fun_prop)
      (u.mem_nhds (by simpa))
  apply eventually_all.mpr
  intro i
  exact (show ContinuousAt (fun x => -c 0*x+c i*x) (0:ℝ) by fun_prop)
    (u.mem_nhds (by simpa))

end
end Three.Clocks
