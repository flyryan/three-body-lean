import FastSeedAround

/-! Change the reference date to the first sample. The other rates become their differences from the first. -/
namespace Three.FastSeed
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid FastHead MvPolynomial
variable {m : Data} {n : ℕ} {S : Set Snapshot} {I : Set ℝ}
variable {c : Fin n → ℝ} {s t : ℝ} {p v : ℝ → Triple} {z : Snapshot} {F : Code n}
variable {b : Fin (n+1) → ℝ} {l r : ℝ} {x : ℝ → Block n}

theorem choose (j : Room S) (a : Generic m S c) {g : Phase} (e : g ∉ equationsOf S) :
    ∃ z ∈ S, Complete m S c z ∧ observe (relative z) g ≠ 0 := by
  obtain ⟨A,p,q⟩ := a
  obtain ⟨z,h,k,w⟩ := j A p g e
  exact ⟨z,h,q _ h k,w⟩

theorem shorter (H : Region m S) (u : m.Persists S) (j : Room S)
    (w : b 0 ≠ 0) (e : Generic m S (Fin.tail b)) : FastHead.Rigid m S b := by
  obtain ⟨z,a,y,_⟩ := choose j e H.prime.one_notMem
  obtain ⟨I,p,v,k,f,h,d⟩ := local_run H u a
  have t := sample h d 0 (Fin.tail b)
  have o := Sampled.times_open (c:=Fin.tail b) (s:=0) h.op
  obtain ⟨l,r,q,i⟩ := mem_nhds_iff_exists_Ioo_subset.mp (o.mem_nhds (Sampled.zero_mem k _))
  obtain ⟨x,m'⟩ := small t o (Sampled.times_interval h.interval) (y h k f) q i
  intro F G P Q D h k i v
  exact FastHead.rigid H w (q.1.trans q.2) x m' h k i v

def shift (b : Fin (n+1) → ℝ) : Fin n → ℝ := fun i => b i.succ - b 0

theorem at_launch (h : t ∈ Sampled.times I 0 (shift b)) (k : 0 ∈ I) :
    t ∈ Sampled.times I (-(b 0 * t)) b := by
  intro i
  cases i using Fin.cases with
  | zero => rwa [neg_add_cancel]
  | succ i =>
    rw [show -(b 0*t) + b i.succ*t = 0 + shift b i*t by unfold shift; ring]
    exact h i

theorem reindex (b : Fin (n+1) → ℝ) (t : ℝ) :
    Sampled.readings p v (-(b 0 * t)) b t =
      Fin.cons (p 0,v 0) (Sampled.readings p v 0 (shift b) t) := by
  funext i
  cases i using Fin.cases with
  | zero => simp only [Fin.cons_zero,Sampled.readings,neg_add_cancel]
  | succ i =>
    rw [Fin.cons_succ]
    simp only [Sampled.readings,shift,zero_add]
    rw [show -(b 0*t) + b i.succ*t = (b i.succ - b 0)*t by ring]

end
end Three.FastSeed
