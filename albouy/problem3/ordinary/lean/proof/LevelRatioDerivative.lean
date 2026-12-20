import LevelRatioCut

/-! At a constant ratio, multiplying the Newtonian derivation by the denominator preserves the cut ideal. -/
namespace Three.LevelRatio
noncomputable section
open RealPhase RealPhase.Data Filter Topology
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {P : Ideal Phase} {f g : Phase} {r : Snapshot}


def bracket (m : Data) (g f : Phase) := g*m.derivative f - m.derivative g*f

theorem scaled_law (m : Data) (g : Phase) : Law (fun x => g*m.derivative x) where
  add a b := by rw [m.law.add,mul_add]
  mul a b := by
    change g*m.derivative (a*b) = g*m.derivative a*b+a*(g*m.derivative b)
    rw [prodD m.law];ring

theorem stable (a : bracket m g f ∈ equationsOf (m.shell h ℓ)) :
    ∀ y ∈ cut m h ℓ f, g*m.derivative y ∈ cut m h ℓ f := by
  let B := cut m h ℓ f
  have t : equationsOf (m.shell h ℓ) ≤ B := le_sup_left
  have j : f ∈ B := (show Ideal.span {f} ≤ B from le_sup_right)
    (Ideal.subset_span (Set.mem_singleton f))
  have d : g*m.derivative f ∈ B := by
    have e := B.add_mem (t a) (B.mul_mem_left (m.derivative g) j)
    rwa [bracket,sub_add_cancel] at e
  intro y u
  obtain ⟨b,w,c,p,rfl⟩ := Submodule.mem_sup.mp u
  obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp p
  have k := joint_invariant (m.shell_minimal h ℓ) b w
  rw [m.law.add,mul_add,prodD m.law,mul_add]
  exact B.add_mem (B.mul_mem_left g (t k)) (B.add_mem
    (by rw [←mul_assoc];exact B.mul_mem_right v d)
    (B.mul_mem_left g (B.mul_mem_right (m.derivative v) j)))

theorem prime (a : bracket m g f ∈ equationsOf (m.shell h ℓ))
    (j : P ∈ (cut m h ℓ f).minimalPrimes) (u : g ∉ P) : m.Invariant P := by
  intro y z
  have s := stable_prime sc (scaled_law m g) (stable a) j y z
  exact (j.1.1.mem_or_mem s).resolve_left u

end
end Three.LevelRatio
