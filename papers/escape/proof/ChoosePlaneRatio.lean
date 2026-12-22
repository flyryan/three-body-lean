import ChoosePlaneAlong

/-! A rational invariant is constant on the algebraic hull of any ordinary arc meeting its domain. -/
namespace Three.ChoosePlane
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace ZeroPlane MvPolynomial
variable {m : Data} {h : ℝ} {r t : Snapshot} {n e d : V ℝ} {I : Set ℝ} {Q V₀ : ℝ → Triple} {s : ℝ}


open Symmetry LevelRatio
variable {P : Ideal Phase} {f g : Phase}

theorem stable (k : m.Invariant P) (a : LevelRatio.bracket m g f ∈ P) :
    ∀ y ∈ (P ⊔ Ideal.span ({f} : Set Phase)), g*m.derivative y ∈ (P ⊔ Ideal.span ({f} : Set Phase)) := by
  let B := (P ⊔ Ideal.span ({f} : Set Phase))
  have t : P ≤ B := le_sup_left
  have j : f ∈ B := (show Ideal.span {f} ≤ B from le_sup_right)
    (Ideal.subset_span (Set.mem_singleton f))
  have d : g*m.derivative f ∈ B := by
    have e := B.add_mem (t a) (B.mul_mem_left (m.derivative g) j)
    rwa [LevelRatio.bracket,sub_add_cancel] at e
  intro y u
  obtain ⟨b,w,c,p,rfl⟩ := Submodule.mem_sup.mp u
  obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp p
  have k := k b w
  rw [m.law.add,mul_add,prodD m.law,mul_add]
  exact B.add_mem (B.mul_mem_left g (t k)) (B.add_mem
    (by rw [←mul_assoc];exact B.mul_mem_right v d)
    (B.mul_mem_left g (B.mul_mem_right (m.derivative v) j)))


theorem propagate (a : LevelRatio.bracket m g f ∈ Trace.ideal m r) (u : observe (relative r) g ≠ 0)
    (y : observe (relative r) f = 0) : f ∈ Trace.ideal m r := by
  let Z := RingHom.ker (observe (relative r))
  let B := core (scaled_law m g) Z
  have p : B.IsPrime := core_prime sc _ (RingHom.ker_isPrime _)
  have v : g ∉ B := fun t => u (RingHom.mem_ker.mp (core_le _ _ t))
  have e : B ≤ Trace.ideal m r := by
    apply maximal m.law (core_le _ _)
    intro x l
    have b : g*m.derivative x ∈ B := core_stable (scaled_law m g) Z x l
    exact (p.mem_or_mem b).resolve_left v
  have z : Trace.ideal m r ⊔ Ideal.span {f} ≤ Z :=
    sup_le (core_le _ _) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr y)))
  have l := maximal (scaled_law m g) z (stable (core_stable m.law _) a)
  have b : Ideal.span {f} ≤ B := le_sup_right.trans l
  exact e (b (Ideal.subset_span (Set.mem_singleton f)))

end
end Three.ChoosePlane
