import PlaceRate

/-! The allowed altitudes form a cone, and an altitude velocity is itself an allowed direction. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E : Type} [Field E] {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {φ : Phase →+* E} {r : Snapshot} {t : Edge} {k : Link (φ.comp sc) (RingHom.id ℝ)}
  {W T : V ℝ}
  [LinearOrder E] [IsStrictOrderedRing E]

open MvPolynomial


omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma high (w : Ruler.At m h ℓ S φ) (a : Axes t S) : Axial.H t (φ ∘ position)≠0 := by
  have x := a.nz w true
  rw [hom] at x
  exact x

lemma spread (w : Ruler.At m h 0 S φ) (a : Axes t S) (u : m.Persists S)
    (n : ¬algebraicRates S) (z : E) :
    ∃ K : Link (φ.comp sc) (φ.comp sc), K.vec (unit φ t) (unit φ t) ∧
      K.vec (Axial.H t (φ ∘ position)) (z • Axial.H t (φ ∘ position)) := by
  obtain ⟨_,_,_,f,_,_,b,g⟩ := (a.moves w u n).split
  exact vary f (held f.law b).2 g (high w a) z

lemma cone (w : Ruler.At m h 0 S φ) (a : Axes t S) (u : m.Persists S)
    (n : ¬algebraicRates S) (i : admits t S W T) (x : ℝ) : admits t S W (x • T) := by
  obtain ⟨L,l,p⟩ := admitted w i
  obtain ⟨M,b,d⟩ := spread w a u n ((φ.comp sc) x)
  exact equivalent w (M.next L b l) (M.next L d (L.scale (L.const x) p))

lemma crossing (w : Ruler.At m h 0 S φ) (a : Axes t S) (u : m.Persists S)
    (n : ¬algebraicRates S) (i : r∈S) :
    admits t S (bearing t r.1.pair) (Axial.H t r.2.pair) := by
  obtain ⟨z,d⟩ := Oval.old w a true
  rw [direction,hom] at d
  obtain ⟨L,b,j⟩ := spread w a u n z
  have v : L.vec (pack (unit φ t) (Axial.H t (φ ∘ position)))
      (pack (unit φ t) (Axial.H t (φ ∘ velocity))) := by
    rintro (i|i)
    · exact b i
    change L.rel _ (Axial.axis t true (φ ∘ velocity) i)
    rw [d]
    exact j i
  intro p f
  have g := L.vanish (L.eval v p) ((equations w t p).mpr f)
  have c := (survey w t velocity p).mp g r i
  rwa [read_v (w.valid _ i)] at c

end
end Three.Place
