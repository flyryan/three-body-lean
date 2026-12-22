import SampleGraphKernel

/-! Use the common limit on the original coordinates and forget all auxiliary coordinates. -/
namespace Three.SampleGraph
noncomputable section
open MvPolynomial Filter Topology Set SampleSwap SampleLimit SampleTerm
variable {ι κ : Type} {P : Test ι} {f : Signal ι}


def converges (P : Test ι) (f : Signal ι) (s a : ℝ) : Prop :=
  (∀ᶠ t in 𝓝[>] (0:ℝ), ∃ x, P s t x) ∧
  ∀ w : ℝ → ι → ℝ, (∀ᶠ t in 𝓝[>] (0:ℝ), P s t (w t)) →
    Tendsto (fun t => f s t (w t)) (𝓝[>] (0:ℝ)) (𝓝 a)

lemma transfer {p q z : Equation (ι ⊕ κ)} {g : Signal ι}
    (r : Models g p q) (u : Models f p z)
    (k : ∀ s t x, g s t x = 0 ↔ P s t x)
    {s a : ℝ} (h : converges P f s a) :
    approaches (atClock s) (p^2+q^2) z a := by
  have cut (t : ℝ) (x : ι → ℝ) (w : κ → ℝ) :
      val s t (Sum.elim x w) (p^2+q^2) = 0 ↔
        val s t (Sum.elim x w) p = 0 ∧ P s t x := by
    rw [map_add,map_pow,map_pow,sqs,←k]
    exact and_congr_right fun j => by rw [r.sound j]
  constructor
  · filter_upwards [h.1] with t e
    obtain ⟨x,b⟩ := e
    obtain ⟨w,l⟩ := r.feasible s t x
    exact ⟨Sum.elim x w,(cut ..).mpr ⟨l,b⟩⟩
  intro y hy
  let x := fun t => y t ∘ Sum.inl
  let w := fun t => y t ∘ Sum.inr
  have e (t : ℝ) : Sum.elim (x t) (w t) = y t := by
    funext i
    cases i <;> rfl
  have v := hy.mono fun t b => (cut t (x t) (w t)).mp (by rw [e];exact b)
  apply (h.2 x (v.mono fun _ j => j.2)).congr'
  filter_upwards [v] with t b
  change f s t (x t) = val s t (y t) z
  rw [←e t,u.sound b.1]

end
end Three.SampleGraph
