import PatchImage

/-! Density holds for the Cartesian and lifted physical observations, without a primality assumption on S. -/
namespace Three.Patch
noncomputable section
open MvPolynomial RealPhase RealPhase.Data Filter Topology
variable {n : ℕ} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}

lemma strict_cost {A : Type} [CommRing A] {I J : Ideal A} (p : I.IsPrime)
    (a : I.height=4) (b : I<J) : 5≤J.height := by
  rw [Ideal.height_eq_inf_minimalPrimes]
  refine le_iInf₂ fun P k => ?_
  have := k.1.1
  have d := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_lt_of_le b k.1.2)
  rwa [a,show (4:ℕ∞)+1=5 by norm_num] at d

theorem dense (s : S ⊆ m.shell h ℓ) {v : Fin 8 → CartesianRing} (a : room S v) :
    cartEquations S=cartEquations (m.shell h ℓ) ∧
    equationsOf S=equationsOf (m.shell h ℓ) := by
  have e : (cartEquations S).height≤4 := by
    simpa using cost a (k:=4) (by decide)
  have t : cartEquations (m.shell h ℓ) ≤ cartEquations S :=
    fun _ j _ k => j _ (s k)
  have u : equationsOf (m.shell h ℓ) ≤ equationsOf S :=
    fun _ j _ k => j _ (Set.image_mono s k)
  have c := (m.shell_real h ℓ).2.2.2
  have l : (equationsOf (m.shell h ℓ)).height=4 :=
    (cartesian_count shell_valid).symm.trans c.2
  have d : (equationsOf S).height≤4 :=
    (cartesian_count (m:=m) (fun r k => (s k).1)).symm.le.trans e
  constructor
  · by_contra f
    exact (by decide : ¬(5:ℕ∞)≤4)
      ((strict_cost c.1 c.2 (lt_of_le_of_ne t (Ne.symm f))).trans e)
  · by_contra f
    exact (by decide : ¬(5:ℕ∞)≤4) ((strict_cost (m.shell_minimal h ℓ).1.1 l
      (lt_of_le_of_ne u (Ne.symm f))).trans d)

end
end Three.Patch
