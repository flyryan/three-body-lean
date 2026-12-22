import ApsisMoveFinal

/-! Track the generic orientation separately from the fixed spin and energy. -/
namespace Three.ApsisFamily
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Umbilic Ruler Axial LineKepler ApsisEnergy
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h t k : ℝ} {ℓ : V ℝ}
  {r b : Snapshot} {S : Set Snapshot} {P : Ultrafilter State}


def fixed (m : Data) (t : ℝ) (S : Set Snapshot) :=
  ∃ d : V ℝ, ∀ z∈S, apsis m t z=d

lemma H_at (w : Ruler.At m h ℓ S φ) (a : S ⊆ ApsisEnergy.locus m t h ℓ) :
    φ ∘ LineKepler.H=scalar φ ∘ Ruler.spin m t ℓ :=
  vector_at w _ _ fun _ i => (read_H (w.valid _ i)).trans ((a i).2.spin (a i).1)

lemma E_at (w : Ruler.At m h ℓ S φ) (a : S ⊆ ApsisEnergy.locus m t h ℓ)
    (j : b∈ApsisEnergy.locus m t h ℓ) :
    φ (E₂ (μ m t))=scalar φ (LineKepler.energy (μ m t) b) :=
  scalar_at w _ _ fun _ i => (read_E (w.valid _ i) _).trans
    ((reading (a i).1 (a i).2).trans (reading j.1 j.2).symm)

lemma varies (w : Ruler.At m h ℓ S φ) (n : ¬fixed m t S) :
    ∀ d : V ℝ, φ ∘ A (μ m t)≠scalar φ ∘ d := by
  intro d l
  apply n
  refine ⟨d,fun z i => ?_⟩
  rw [apsis,←read_A (w.valid z i)]
  funext j
  have e : φ (A (μ m t) j)=φ (sc (d j)) := congrFun l j
  rw [←sub_eq_zero,←map_sub,w.vanishes] at e
  have a := e _ (Set.mem_image_of_mem relative i)
  rw [map_sub,read_scalar (w.valid z i)] at a
  exact sub_eq_zero.mp a

end
end Three.ApsisFamily
