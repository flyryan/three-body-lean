import ClocksDelay

/-! The shortened polynomial is an identity at the prescribed first state. -/
namespace Three.Clocks
noncomputable section
open RealPhase RealPhase.Data Sampled MvPolynomial Filter Topology Set
variable {n : ℕ} {I : Set ℝ} {p v : ℝ → Triple} {s t : ℝ} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}

lemma reduce {c : Fin (n+1) → ℝ} {f : Sampled.Poly (n+1)}
    (u : S ⊆ m.shell h ℓ) (d : Patch.family S)
    (e : ∀ y∈S, holds m c f y) (k : r∈m.shell h ℓ) :
    holds m (delay c) (cut r f) r := by
  obtain ⟨I,p,v,j,y,z,a⟩ := m.local_existence k.1
  have g : (p 0,v 0)=r := Prod.ext y z
  rw [←g] at k ⊢
  apply from_germ a j (zero_mem j _)
  filter_upwards [small_times a.op j c] with t b
  have w := Sampled.transfer u d e a b.1 ((m.shell_real h ℓ).2.1 a j b.1 k) b.2
  rw [watch,sample_times,←shorten,RingHom.comp_apply] at w
  exact w

def share (m : Data) (S : Set Snapshot) :=
  ∀ ⦃n : ℕ⦄ (c : Fin n → ℝ), (∀ i, 0<c i) → StrictMono c →
    ∀ f : Sampled.Poly n, ∀ y∈S, holds m c f y → ∀ z∈S, holds m c f z

lemma empty_list {c : Fin 0 → ℝ} {f : Sampled.Poly 0} (k : r∈m.shell h ℓ)
    (e : holds m c f r) : allValues (m.shell h ℓ) f := by
  obtain ⟨I,p,v,j,y,z,a⟩ := m.local_existence k.1
  have g : (p 0,v 0)=r := Prod.ext y z
  rw [←g] at e
  intro t x _
  have w := (criterion a j).mp e t (fun i => Fin.elim0 i)
  rw [watch,show readings p v 0 c t=x from funext (fun i => Fin.elim0 i)] at w
  exact w

end
end Three.Clocks
