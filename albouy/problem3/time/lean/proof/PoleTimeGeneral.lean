import PoleTimePoly

/-! Abstract promotion of autonomous polynomial determination to explicit time. -/
namespace Three.PoleTime
noncomputable section
open Filter Topology RealPhase
open Data
variable {m : Data} {S : Set Snapshot} {I : Set ℝ} {p v : ℝ → Triple}
variable {t s h : ℝ} {L : V ℝ}


/-- Every polynomial identity in time and one state on the given arc is exactly a
polynomial identity on an independently chosen time and a state of S. -/
def Determines (I : Set ℝ) (p v : ℝ → Triple) (S : Set Snapshot) :=
  ∀ F : Law, (∀ t ∈ I, atTime t (p t,v t) F = 0) ↔
    ∀ u : ℝ, ∀ r ∈ S, atTime u r F = 0

theorem explicit (u : m.CartesianMotion I p v) (b : Trace.arc I p v ⊆ S)
    (j : ∀ r ∈ S, m.Valid r) (c : NoClock m S) :
    Determines I p v S ↔ equationsOf (Trace.arc I p v) = equationsOf S := by
  constructor
  · intro e
    apply le_antisymm
    · intro f d
      have q : ∀ t ∈ I, atTime t (p t,v t) (Sampled.lift 0 f) = 0 := by
        intro t w
        rw [embed (Trace.valid u _ (Trace.holds w))]
        exact Trace.on_arc.mp d t w
      rintro _ ⟨r,a,rfl⟩
      have z := (e _).mp q 0 r a
      rw [embed (j _ a)] at z
      exact z
    exact fun _ h _ d => h _ (Set.image_mono b d)
  intro e F
  refine ⟨?_,fun q t a => q t _ (b (Trace.holds a))⟩
  intro y s r w
  have h : Silent (inTime F).coeff (inTime F).natDegree I p v := by
    intro t a
    rw [←evaluate (Trace.valid u _ (Trace.holds a))]
    exact y t a
  rw [evaluate (j _ w),value]
  apply Finset.sum_eq_zero
  intro i v
  have q : read r ((inTime F).coeff i) = 0 :=
    detect u e c h i (Nat.le_of_lt_succ (Finset.mem_range.mp v)) _
      (Set.mem_image_of_mem _ w)
  rw [q,zero_mul]

theorem to_cartesian (u : m.CartesianMotion I p v) (j : ∀ r ∈ S, m.Valid r)
    (c : NoClock m S) (b : Trace.arc I p v ⊆ S)
    (a : Determines I p v S) :
    cartEquations (Trace.arc I p v) = cartEquations S := by
  rw [cart_comap (Trace.valid u),cart_comap j,(explicit u b j c).mp a]

end
end Three.PoleTime
