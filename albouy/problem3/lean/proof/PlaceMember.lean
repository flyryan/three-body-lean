import PlaceSquare

/-! A transfer principle to all real positions, including states at rest. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E : Type} [Field E] {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {φ : Phase →+* E} {r : Snapshot} {t : Edge} {k : Link (φ.comp sc) (RingHom.id ℝ)}
  [LinearOrder E] [IsStrictOrderedRing E] {u v : Idx → E} {a b : Idx → ℝ} {x : E} {y : ℝ}

open MvPolynomial

theorem member (w : Ruler.At m h ℓ S φ) (A : Axes t S) (n : ¬algebraicRates S)
    (cl : m.algebraicOnEnergy h S) (s : m.Valid r) (e : m.energy r.1 r.2=h)
    (q : k.vec (φ ∘ position) r.1.pair)
    (l : ∀ i, k.rel (φ (rootVar i)) (dist r.1.pair i))
    (p : k.vec u a) (d : k.vec v b)
    (i : Along t (direction φ t) u) (j : Along t (direction φ t) v)
    (o : weight m (φ.comp sc) u v=0) (a0 : a≠0) (x0 : x≠0)
    (f : φ ∘ velocity=x • u+v) (g : r.2.pair=y • a+b) : r∈S := by
  have h := energy w s e l
  rw [f,g] at h
  have z := square p d o a0 h
  obtain ⟨_,F,G⟩ := cl
  refine (G _ s).mpr ⟨e,?_⟩
  intro m'
  have t' : F m'∈cartEquations S := fun _ a' => ((G _ (w.valid _ a')).mp a').2 _
  have old := Oval.generic w A n (Oval.old w A) rfl t'
  rw [f] at old
  have other : Along t (direction φ t) ((-x) • u+v) := by
    simpa only [one_smul] using combine (a:=-x) (b:=1) i j
  have opp := Oval.generic w A n other (by rw [f,splitWeight o,splitWeight o,neg_mul_neg]) t'
  rw [cartVars,g]
  exact transfer q p d z x0 _ old opp

end
end Three.Place
