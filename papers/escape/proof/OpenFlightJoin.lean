import OpenFlightEnds

/-! Joining the ordinary time derivatives across the launch. -/
namespace Three.OpenFlight
noncomputable section
open RealPhase PathForce TailKernel TailChart TailFlight TailPair LaunchChart Filter Topology Set
variable {m : Data} {σ k d ν : ℝ} {x y p : State} {f g : ℝ → State} {I : Set ℝ}


def two (f g : ℝ → State) (t : ℝ) := if 0≤t then f t else g t

theorem right (f g : ℝ → State) {t : ℝ} (ht : 0≤t) : two f g t=f t := ite_eq_left ht

theorem left {t : ℝ} (e : f 0=g 0) (ht : t≤0) : two f g t=g t := by
  rcases ht.eq_or_lt with rfl|h
  · exact (right f g le_rfl).trans e
  · exact ite_eq_right (not_le.mpr h)

theorem join_rate (a : HasDerivAt f (m.drift (f 0)) 0)
    (b : HasDerivAt g (m.drift (g 0)) 0) (e : f 0 = g 0) :
    HasDerivAt (two f g) (m.drift (two f g 0)) 0 := by
  have r : HasDerivWithinAt (two f g) (m.drift (f 0)) (Ici 0) 0 :=
    a.hasDerivWithinAt.congr (fun t h => right f g h) (right f g le_rfl)
  have l : HasDerivWithinAt (two f g) (m.drift (g 0)) (Iic 0) 0 :=
    b.hasDerivWithinAt.congr (fun t h => left e h) (left e le_rfl)
  rw [←e] at l
  rw [right f g le_rfl, ←hasDerivWithinAt_univ,← Iic_union_Ici (a:=(0:ℝ))]
  exact l.union r

theorem combine (a : Side m 1 x) (b : Side m (-1) x) : Both m x := by
  obtain ⟨f,J,h,u,F,U⟩ := a
  obtain ⟨g,K,j,v,G,V⟩ := b
  have e := F.trans G.symm
  have r : ∀ t : ℝ, 0≤t → t∈J := fun t k => by simpa using u t k
  have l : ∀ t : ℝ, t≤0 → t∈K := fun t k => by simpa using v (-t) (neg_nonneg.mpr k)
  refine ⟨two f g,⟨isOpen_univ,isPreconnected_univ,?_,?_⟩,(right f g le_rfl).trans F,
    U.congr (fun t ht => right f g (by simpa using ht)),
    V.congr (fun t ht => left e (by simpa using ht))⟩
  · intro t _
    rcases le_total 0 t with k|k
    · rw [right f g k]
      exact h.ok t (r t k)
    · rw [left e k]
      exact j.ok t (l t k)
  · intro t _
    rcases lt_trichotomy 0 t with k|k|k
    · rw [right f g k.le]
      exact (h.dif t (r t k.le)).congr_of_eventuallyEq
        ((eventually_gt_nhds k).mono fun _ y => right f g y.le)
    · subst t
      exact join_rate (h.dif 0 (r 0 le_rfl)) (j.dif 0 (l 0 le_rfl)) e
    · rw [left e k.le]
      exact (j.dif t (l t k.le)).congr_of_eventuallyEq
        ((eventually_lt_nhds k).mono fun _ y => left e y.le)

end
end Three.OpenFlight
