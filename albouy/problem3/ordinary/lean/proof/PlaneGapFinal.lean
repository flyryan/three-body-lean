import PlaneGapAll

/-! Every proper invariant family within a prescribed physical plane needs at least two additional equations. -/
namespace Three.PlaneGap
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot} {P : Ideal CartesianRing}


variable {n : V ℝ} {f : Phase}

theorem family (s : S ⊆ slice m h ℓ n) (j : n ≠ 0)
    (u : m.Persists S) (z : f ∈ equationsOf S) (w : f ∉ equationsOf (slice m h ℓ n)) :
    8 ≤ (cartEquations S).height := by
  have a : S ⊆ m.shell h ℓ := fun _ k => (s k).1
  have b : Family.locus m S ⊂ slice m h ℓ n := by
    refine ⟨?_,fun e => w (Family.antitone e (by rw [Family.equations a];exact z))⟩
    intro r k
    refine ⟨Family.level a k,(plane_columns k.1).mpr ?_⟩
    intro v i
    apply RingHom.mem_ker.mp
    apply k.2
    rintro _ ⟨x,t,rfl⟩
    exact (plane_columns (a t).1).mp (s t).2 v i
  rw [←Family.cart a]
  exact strict b j (Family.persists a u) (Family.closed a)

theorem common (s : S ⊆ slice m h ℓ n) (j : n ≠ 0)
    (z : ∀ r ∈ S, f ∈ Trace.ideal m r) (w : f ∉ equationsOf (slice m h ℓ n)) :
    8 ≤ (cartEquations S).height := by
  let T := {t | ∃ r ∈ S, t ∈ Trace.hull m r}
  have b : T ⊆ slice m h ℓ n := by
    rintro t ⟨r,k,y⟩
    exact ⟨Trace.level (s k).1 y,Trace.keep_plane (s k).1.1 (s k).2 _ y⟩
  have u : m.Persists T := by
    rintro I Q V₀ a i x l k ⟨r,y,v⟩
    exact ⟨r,y,Trace.persistent m r a l k v⟩
  have e : f ∈ equationsOf T := by
    rintro _ ⟨t,⟨r,k,y⟩,rfl⟩
    exact y.2 (z r k)
  have v : S ⊆ T := fun r k => ⟨r,k,Trace.seed (s k).1.1⟩
  exact (family b j u e w).trans (Ideal.height_mono (fun _ l _ k => l _ (v k)))

theorem arc {I : Set ℝ} {Q V₀ : ℝ → Triple} {t : ℝ}
    (a : m.CartesianMotion I Q V₀) (k : t ∈ I) (e : (Q t,V₀ t) ∈ slice m h ℓ n)
    (j : n ≠ 0) :
    equationsOf (Trace.arc I Q V₀) = equationsOf (slice m h ℓ n) ∨
      8 ≤ (cartEquations (Trace.arc I Q V₀)).height := by
  have s : Trace.hull m (Q t,V₀ t) ⊆ slice m h ℓ n :=
    fun _ u => ⟨Trace.level e.1 u,Trace.keep_plane e.1.1 e.2 _ u⟩
  rcases s.eq_or_ssubset with b|b
  · left
    rw [Trace.exact_ideal a k,←Trace.equations e.1.1,b]
  right
  rw [(Trace.same_equations a k).1]
  exact strict b j (Trace.persistent m _) (Trace.closed e.1)

end
end Three.PlaneGap
