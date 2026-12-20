import SpinAxisSpin

/-! Two possible orientations on an arbitrary nonzero angular momentum level. -/
namespace Three.SpinAxis
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic _root_.Three.Dilation
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {i : Bool} {g : ℝ →+* E} {φ : Phase →+* E}
  {D F Z : E → E} {c d : E} {x y u v z : V E} {Q U A : Idx → E}


lemma Sector.angle (s : Sector t i ℓ r) : area r ⋆₃ ℓ=0 := by
  by_cases n : area r=0
  · rw [n,zero_dot]
  obtain ⟨c,z⟩ := Symmetry.Gram.Coordinates.proportional s.1.1
    (Umbilic.pos (Axial.both n t i)).ne'
  have a : area r ⋆₃ (r.1.pair ∘ Sum.inl)=0 := cross_dot_l _ _
  have b : area r ⋆₃ (r.1.pair ∘ Sum.inr)=0 := cross_dot_r _ _
  rw [z,dot_mul]
  cases i <;> cases t <;>
    simp [Axial.axis,Axial.B,Axial.H,sides,dot_add,dot_sub,a,b]

variable (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u₀ : m.Persists S) (n : ∃ r∈S, area r≠0)
    (k : (cartEquations S).height=(positionEquations S).height+5)
include s p u₀ n k

theorem directions (l : Match m t S) :
    (∀ r∈S, Pair t r) ∧ ∃ i, ∀ r∈S, Fixed t i r ∧ Sector t i ℓ r := by
  obtain ⟨U,j,b⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have w : Ruler.At m h ℓ S (germAt U) := ⟨s,j⟩
  have z (i) : 0<germAt U (rootVar i) := b _ (Jacobi.pos_root w.valid i)
  obtain ⟨F,Z,e⟩ := Dilation.actual w u₀ n ((VelocityGap.detect s p u₀ n).mp k).2 z
  obtain ⟨a,i,g⟩ := SpinAxis.all w n l e
  exact ⟨a,i,fun r j => ⟨g _ j,sector (s j) l.mass (a _ j) (g _ j)⟩⟩

theorem classify :
    ∃ t i, Match m t S ∧ ∀ r∈S, Pair t r ∧ Fixed t i r ∧ Sector t i ℓ r := by
  obtain ⟨t,l⟩ := Axial.choose.mp (ForceSplit.symmetry s p u₀ n k)
  obtain ⟨a,i,g⟩ := directions s p u₀ n k l
  exact ⟨t,i,l,fun r j => ⟨a _ j,g _ j⟩⟩

theorem angle : ∀ r∈S, area r ⋆₃ ℓ=0 := by
  obtain ⟨t,i,_,g⟩ := classify s p u₀ n k
  exact fun _ j => (g _ j).2.2.angle

omit k in
theorem finite (z : ∃ r∈S, area r ⋆₃ ℓ≠0) (l : Shape.lengths S) :
    (cartEquations S).height=(positionEquations S).height+6 ∧ algebraicRates S ∧ finiteRates S := by
  have a : algebraicRates S := by
    by_contra b
    obtain ⟨r,j,e⟩ := z
    exact e (angle s p u₀ n ((VelocityGap.free_iff s p u₀ n b).mpr l) r j)
  exact ⟨(rates_iff p).mpr a,a,rates_finite s p a⟩

end
end Three.SpinAxis
