import FastZoneFinal
import SampledFinal

/-! Typical launches tested by countably many nonzero polynomials. The conclusion persists on any smaller open interval. -/
namespace Three.FastSeed
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid FastHead MvPolynomial
variable {m : Data} {n : ℕ} {S : Set Snapshot} {I : Set ℝ}
variable {c : Fin n → ℝ} {s t : ℝ} {p v : ℝ → Triple} {z : Snapshot} {F : Code n}
variable {b : Fin (n+1) → ℝ} {l r : ℝ} {x : ℝ → Block n}

def Complete (m : Data) (S : Set Snapshot) (c : Fin n → ℝ) (z : Snapshot) :=
  ∀ ⦃I : Set ℝ⦄ ⦃p v : ℝ → Triple⦄ ⦃s : ℝ⦄, m.CartesianMotion I p v → s ∈ I → (p s,v s) = z →
    Full S (Sampled.times I s c) (Sampled.readings p v s c)

def Generic (m : Data) (S : Set Snapshot) (c : Fin n → ℝ) :=
  ∃ A : ℕ → Phase, (∀ i, A i ∉ equationsOf S) ∧
    ∀ z ∈ S, (∀ i, observe (relative z) (A i) ≠ 0) → Complete m S c z

def Room (S : Set Snapshot) :=
  ∀ A : ℕ → Phase, (∀ i, A i ∉ equationsOf S) →
    ∀ g : Phase, g ∉ equationsOf S →
      ∃ z ∈ S, (∀ i, observe (relative z) (A i) ≠ 0) ∧ observe (relative z) g ≠ 0

theorem small (a : Runs m S c I x) (o : IsOpen I) (i : IsPreconnected I)
    (d : Full S I x) (h : s ∈ Ioo l r) (k : Ioo l r ⊆ I) :
    Runs m S c (Ioo l r) x ∧ Full S (Ioo l r) x := by
  refine ⟨⟨fun t j => a.stays t (k j), fun t j => a.valid t (k j), fun t j => a.phase t (k j)⟩,?_⟩
  intro f z
  apply d
  have u : (fun t => Sampled.point t (x t) f) =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds h] with t j using z t j
  exact fun t j => (a.timed o f).eqOn_of_preconnected_of_eventuallyEq
    (g:=fun _ => 0) analyticOnNhd_const i (k h) u j

theorem local_run (H : Region m S) (u : m.Persists S) (a : z ∈ S) :
    ∃ I p v, (0:ℝ) ∈ I ∧ (p 0,v 0) = z ∧ m.CartesianMotion I p v ∧
      ∀ t ∈ I, (p t,v t) ∈ S := by
  obtain ⟨I,p,v,j,g,k,b⟩ := m.local_existence (p:=z.1) (v:=z.2) (H.valid _ a)
  have e : (p 0,v 0) = z := Prod.ext g k
  exact ⟨I,p,v,j,e,b,fun _ h => u b j h (e.symm ▸ a)⟩

end
end Three.FastSeed
