import OvalSpecialize

/-! The entire set of allowed velocities at a real configuration belongs to a relatively algebraic family when it lifts to the two generic axes. -/
namespace Three.Oval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {Z : E → E} {t : Edge}


open MvPolynomial
variable {q u v : Triple}

lemma atOrdinary [LinearOrder E] [IsStrictOrderedRing E]
    (w : Ruler.At m h ℓ S φ) (a : Axes t S) (n : ¬algebraicRates S)
    (l : (q,u)∈S) (b : Path φ (q,u) v t) (p : m.Centered v) (k : m.kinetic v=m.kinetic u)
    {F : CartesianRing} (j : F∈cartEquations S) :
    eval (cartVars (q,v)) F=0 := by
  obtain ⟨z,i,e,g⟩ := specializes w a l b p k
  have h := generic w a n i g j
  have y := w.valid _ l
  have f : Together φ (observe (relative (q,u))) (φ ∘ position) q.pair := by
    have d := Together.same φ (observe (relative (q,u))) position
    rw [read_q y] at d
    exact d
  have d : Together φ (observe (relative (q,u))) (Sum.elim z (φ ∘ position)) (cartVars (q,v)) := by
    rintro (k|k)
    · exact e k
    exact f k
  have o : RingHom.ker φ≤RingHom.ker (observe (relative (q,u))) := by
    rw [w.kernel]
    exact fun _ a => a _ (Set.mem_image_of_mem relative l)
  exact (Together.eval (coefficients φ y) d F).vanish o h

theorem member [LinearOrder E] [IsStrictOrderedRing E]
    (w : Ruler.At m h ℓ S φ) (a : Axes t S) (n : ¬algebraicRates S)
    (c : m.algebraicOnEnergy h S) (l : (q,u)∈S) (b : Path φ (q,u) v t)
    (p : m.Centered v) (k : m.kinetic v=m.kinetic u) : (q,v)∈S := by
  obtain ⟨_,f,o⟩ := c
  have i := w.valid _ l
  refine (o (q,v) ⟨i.1,i.2.1,p⟩).mpr ⟨?_,fun j => atOrdinary w a n l b p k ?_⟩
  · change m.energy q v=h
    rw [Data.energy,k]
    exact (w.level l).2.1
  exact fun r x => ((o r (w.valid _ x)).mp x).2 j

end
end Three.Oval
