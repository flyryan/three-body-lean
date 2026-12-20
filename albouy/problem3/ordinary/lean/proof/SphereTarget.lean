import SphereReflect

/-! A real target is in the family when its change of velocity lifts to the angular kernel. -/
namespace Three.Sphere
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {E : Type} [Field E] {φ : Phase →+* E} {Z D F : E → E}
  {g : ℝ →+* E} {Q U V₁ W A : Idx → E} {a b : E}
  {u : Triple} {κ : Link (φ.comp sc) (RingHom.id ℝ)}


open MvPolynomial

lemma actual (d : Ruler.At m h ℓ S φ) (c : m.algebraicOnEnergy h S)
    (v : m.Valid r) (e : m.energy r.1 r.2=h) (p : κ.vec (φ ∘ position) r.1.pair)
    (i : κ.vec U r.2.pair) (b : RingHom.ker φ≤RingHom.ker (insert φ U)) :
    r∈S := by
  obtain ⟨_,F,G⟩ := c
  refine (G r v).mpr ⟨e,fun j => ?_⟩
  have f : F j∈cartEquations S := fun _ a => ((G _ (d.valid _ a)).mp a).2 _
  have x : cartIn (F j)∈RingHom.ker φ := by
    rw [d.kernel]
    rw [cart_comap d.valid] at f
    exact f
  have y := RingHom.mem_ker.mp (b x)
  rw [cartRead,fixed,inserted,pos] at y
  have a : κ.vec (Sum.elim U (φ ∘ position)) (cartVars r) := by
    rintro (j|j)
    · exact i j
    exact p j
  exact κ.vanish (κ.eval a (F j)) y

lemma newPoint [LinearOrder E] [IsStrictOrderedRing E]
    (d : Ruler.At m h ℓ S φ) (c : m.algebraicOnEnergy h S)
    (n : ¬algebraicRates S) (x : Tight φ)
    (v : m.Valid r) (e : m.energy r.1 r.2=h) (p : κ.vec (φ ∘ position) r.1.pair)
    (i : κ.vec (φ ∘ velocity) y) (l : κ.vec W (r.2.pair-y))
    (b : spin m (φ.comp sc) (φ ∘ position) W=0)
    (t : weight m (RingHom.id ℝ) r.2.pair r.2.pair=weight m (RingHom.id ℝ) y y) :
    r∈S := by
  by_cases z : r.2.pair=y
  · have f : κ.vec (φ ∘ velocity) r.2.pair := by rw [z];exact i
    exact Sphere.actual d c v e p f (by rw [initial])
  have a := (Oval.positive m (RingHom.id ℝ) (sub_ne_zero.mpr z)).ne'
  have q := mapMirror m a i l
  rw [reach a t] at q
  refine Sphere.actual d c v e p q (Sphere.generic d n x ?_ b)
  exact fun u => sub_ne_zero.mpr z (funext fun j => κ.vanish (l j) (congrFun u j))

end
end Three.Sphere
