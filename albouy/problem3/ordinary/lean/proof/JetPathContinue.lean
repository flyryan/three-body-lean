import JetPathUnique

/-! All initial derivatives vanish if and only if the observation vanishes throughout. -/
namespace Three.JetPath
noncomputable section
open Set Filter Topology
variable {A : Type} [CommRing A] {D : A → A} {f : A} {n : ℕ} {I : Set ℝ} {s t : ℝ} {z : ℝ → A →+* ℝ}

def follows (D : A → A) (I : Set ℝ) (z : ℝ → A →+* ℝ) : Prop :=
  ∀ t∈I, ∀ f, HasDerivAt (fun u => z u f) (z t (D f)) t

def flat (D : A → A) (f : A) (r : A →+* ℝ) : Prop :=
  ∀ j : ℕ, r (D^[j] f)=0

lemma derivatives (a : follows D I z) (s₀ : s∈I) (o : IsOpen I)
    (h : ∀ᶠ x in 𝓝 s, z x f=0) : flat D f (z s) := by
  have e (i : ℕ) : ∀ᶠ x in 𝓝 s, z x (D^[i] f)=0 := by
    induction i with
    | zero => exact h
    | succ i k =>
      rw [Function.iterate_succ_apply']
      filter_upwards [eventually_eventually_nhds.mpr k,o.eventually_mem s₀] with t u v
      exact (a t v _).unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq u)
  exact fun i => (e i).self_of_nhds

theorem propagate [IsNoetherianRing A] (a : follows D I z)
    (o : IsOpen I) (c : IsPreconnected I) (s₀ : s∈I) (t₀ : t∈I)
    (e : flat D f (z s)) : z t f=0 := by
  obtain ⟨k,b,db⟩ := close D f
  let v : ℝ → Vec (k+1) := fun r i => z r (D^[i.val] f)
  let B : ℝ → Mat (k+1) := fun r i j => z r (b i j)
  have u (r) (g : r∈I) : ContinuousAt B r :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (a r g (b i j)).continuousAt
  have w (r) (g : r∈I) : HasDerivAt v (act (B r) (v r)) r := by
    apply hasDerivAt_pi.mpr
    intro i
    have h := a r g (D^[i.val] f)
    rw [db, map_sum] at h
    simp only [map_mul] at h
    exact h
  have y : v s=0 := funext fun i => e i.val
  exact congrFun (unique u w o c s₀ t₀ y) ⟨0,by omega⟩

end
end Three.JetPath
