import SamplePointFinal

/-! All solution branches are allowed. The real constraints need only be feasible near zero. -/
namespace Three.SampleLimit
noncomputable section
open MvPolynomial Filter Topology Set SampleSwap
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]


omit [Fintype ι] in
def approaches (φ : R →+* ℝ) (f z : MvPolynomial ι (Polynomial R)) (a : ℝ) : Prop :=
  (∀ᶠ t in 𝓝[>] (0:ℝ), ∃ x, eval₂Hom (read φ t) x f = 0) ∧
  (∀ w : ℝ → ι → ℝ, (∀ᶠ t in 𝓝[>] (0:ℝ), eval₂Hom (read φ t) (w t) f = 0) →
    Tendsto (fun t => eval₂Hom (read φ t) (w t) z) (𝓝[>] (0:ℝ)) (𝓝 a))

theorem positive [Nontrivial R] (f z : MvPolynomial ι (Polynomial R)) :
    ∃ q : Polynomial R, q ≠ 0 ∧
    ∀ (φ : R →+* ℝ) (a : ℝ), approaches φ f z a → read φ a q = 0 := by
  classical
  obtain ⟨p,k,h⟩ := SamplePoint.select f z
  obtain ⟨q,e,r⟩ := small k
  refine ⟨q,e,?_⟩
  rintro φ a ⟨u,v⟩
  let T (t : ℝ) (x : ι → ℝ) :=
    eval₂Hom (read φ t) x f = 0 ∧ read (read φ t) (eval₂Hom (read φ t) x z) p = 0
  let w (t : ℝ) := Classical.epsilon (T t)
  have l : ∀ᶠ t in 𝓝[>] (0:ℝ), T t (w t) :=
    u.mono fun t g => Classical.epsilon_spec (h (read φ t) g)
  exact r φ (v w (l.mono fun _ y => y.1)) tendsto_id (l.mono fun _ y => y.2)

end
end Three.SampleLimit
