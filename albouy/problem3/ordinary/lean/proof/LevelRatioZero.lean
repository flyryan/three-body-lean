import LevelRatioDerivative

/-! A rational invariant vanishing at one ordinary point of its domain vanishes on the entire joint level. -/
namespace Three.LevelRatio
noncomputable section
open RealPhase RealPhase.Data Filter Topology
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {P : Ideal Phase} {f g : Phase} {r : Snapshot}


theorem zero (l : ℓ ≠ 0) (a : bracket m g f ∈ equationsOf (m.shell h ℓ))
    (w : r ∈ m.shell h ℓ) (j : observe (relative r) g ≠ 0)
    (s : observe (relative r) f = 0) :
    f ∈ equationsOf (m.shell h ℓ) := by
  let _ := RingHom.ker_isPrime (observe (relative r))
  obtain ⟨B,u,k⟩ := Ideal.exists_minimalPrimes_le (point w s)
  have y : g ∉ B := fun t => j (RingHom.mem_ker.mp (k t))
  have p := prime a u y
  have b : m.joint h ℓ ≤ B :=
    (m.shell_minimal h ℓ).1.2.trans (le_sup_left.trans u.1.2)
  have v := (all_joint_primes u.1.1 (height u) l b).mp p
  have c : f ∈ B := u.1.2 ((show Ideal.span {f} ≤ cut m h ℓ f from le_sup_right)
    (Ideal.subset_span (Set.mem_singleton f)))
  rw [joint_unique v (m.shell_minimal h ℓ)] at c
  exact c

theorem subtract (m : Data) (g f : Phase) (a : ℝ) :
    bracket m g (f - sc a * g) = bracket m g f := by
  have d : m.derivative (sc a) = 0 := m.Dconst _
  unfold bracket
  rw [m.law.sub,prodD m.law,d]
  ring

end
end Three.LevelRatio
