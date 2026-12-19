import PlaceView

/-! The real algebraic set of permitted oriented bases and altitude directions. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E : Type} [Field E] {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {φ : Phase →+* E} {r : Snapshot} {t : Edge} {k : Link (φ.comp sc) (RingHom.id ℝ)}
  {W T : V ℝ}

open MvPolynomial


def admits (t : Edge) (S : Set Snapshot) (e z : V ℝ) :=
  ∀ f : R, (∀ r∈S, eval (pack (bearing t r.1.pair) (Axial.H t r.1.pair)) f=0) →
    eval (pack e z) f=0

lemma equations (w : Ruler.At m h ℓ S φ) (t : Edge) (p : R) :
    eval₂ (φ.comp sc) (pack (unit φ t) (Axial.H t (φ ∘ position))) p=0 ↔
    ∀ r∈S, eval (pack (bearing t r.1.pair) (Axial.H t r.1.pair)) p=0 := by
  rw [survey w]
  exact forall_congr' fun a => forall_congr' fun i => by rw [read_q (w.valid a i)]

lemma admitted (w : Ruler.At m h ℓ S φ) (i : admits t S W T) :
    ∃ L : Link (φ.comp sc) (RingHom.id ℝ), L.vec (unit φ t) W ∧
      L.vec (Axial.H t (φ ∘ position)) T := by
  obtain ⟨L,u⟩ := baseLink (fun f j => i f ((equations w t f).mp j))
  exact ⟨L,fun j => u (.inl j),fun j => u (.inr j)⟩

lemma equivalent (w : Ruler.At m h ℓ S φ)
    (a : k.vec (unit φ t) W) (i : k.vec (Axial.H t (φ ∘ position)) T) :
    admits t S W T := by
  have f : k.vec (pack (unit φ t) (Axial.H t (φ ∘ position))) (pack W T) := by
    rintro (j|j)
    · exact a j
    exact i j
  exact fun p v => k.vanish (k.eval f p) ((equations w t p).mpr v)

end
end Three.Place
