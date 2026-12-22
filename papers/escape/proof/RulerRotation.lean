import RulerParallel

/-! A rotating collinear family cannot retain algebraic velocity freedom. The argument uses the complete angular vector and fixed energy. -/
namespace Three.Ruler
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {D Z : E → E}


variable [LinearOrder E] [IsStrictOrderedRing E] {t : E}

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma At.zero (w : At m h ℓ S φ) (g : y (φ ∘ position)=t • x (φ ∘ position))
    (a : x (φ ∘ position) ×₃ x (φ ∘ velocity)=0)
    (b : x (φ ∘ position) ×₃ y (φ ∘ velocity)=0) : ℓ=0 := by
  have z := w.value.symm.trans (vanish _ _ _ t g a b)
  have v : m.mass • ℓ=0 := by
    funext i
    apply (φ.comp sc).injective
    rw [Pi.zero_apply,map_zero]
    exact congrFun z i
  exact (smul_eq_zero.mp v).resolve_left m.mass_pos.ne'

theorem At.rotate (w : At m h ℓ S φ) (s : Straight S)
    (p : m.Persists S) (l : ℓ≠0) (g : y (φ ∘ position)=t • x (φ ∘ position)) :
    y (φ ∘ velocity)=t • x (φ ∘ velocity) := by
  obtain ⟨b,k⟩ := w.coupled s p g
  refine turning ?_ b k
  intro e
  rw [e,smul_zero] at b
  exact l (w.zero g e b)

theorem straight_zero (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (z : Straight S) (n : ¬algebraicRates S) : ℓ=0 := by
  have j := (same_prime s).mp p
  have a := has_snapshot j
  obtain ⟨U,k,_⟩ := Jacobi.generic (W:=relative '' S) j
  have w : At m h ℓ S (germAt U) := ⟨s,k⟩
  obtain ⟨Z,d,f,b⟩ := Jacobi.vertical w.valid w.kernel n
  obtain ⟨t,g⟩ := Symmetry.Gram.Coordinates.proportional (w.straight z) (Umbilic.pos (w.point a)).ne'
  by_contra l
  exact w.immobile a d f b g (w.rotate z u l g)

end
end Three.Ruler
