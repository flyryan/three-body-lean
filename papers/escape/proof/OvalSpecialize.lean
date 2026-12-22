import OvalChord

/-! A lift into the direction plane suffices. The chord map corrects its energy before specializing. -/
namespace Three.Oval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {Z : E → E} {t : Edge}


open MvPolynomial
variable {q u v : Triple}
def Path (φ : Phase →+* E) (r : Snapshot) (v : Triple) (t : Edge) :=
  ∃ z : Idx → E, Along t (direction φ t) z ∧ Together φ (observe (relative r)) z v.pair

lemma coefficients (φ : Phase →+* E) (a : m.Valid r) (x) :
    Share φ (observe (relative r)) ((φ.comp sc) x) ((RingHom.id ℝ) x) := by
  have z := Share.common φ (observe (relative r)) (sc x)
  rw [read_scalar a] at z
  exact z

lemma pairVel (φ : Phase →+* E) (a : m.Valid r) :
    Together φ (observe (relative r)) (φ ∘ velocity) r.2.pair := by
  rw [←read_v a]
  exact Together.same _ _ _

lemma specializes [LinearOrder E] [IsStrictOrderedRing E]
    (w : Ruler.At m h ℓ S φ) (a : Axes t S) (l : (q,u)∈S)
    (b : Path φ (q,u) v t) (p : m.Centered v)
    (k : m.kinetic v=m.kinetic u) :
    ∃ z : Idx → E, Along t (direction φ t) z ∧ Together φ (observe (relative (q,u))) z v.pair ∧
      weight m (φ.comp sc) z z=weight m (φ.comp sc) (φ ∘ velocity) (φ ∘ velocity) := by
  have i := w.valid _ l
  have c := coefficients φ i
  have y := pairVel φ i
  have o := old w a
  by_cases e : v.pair=u.pair
  · exact ⟨_,o,by rw [e];exact y,rfl⟩
  obtain ⟨z,g,r⟩ := b
  have s : RingHom.ker φ≤RingHom.ker (observe (relative (q,u))) := by
    rw [w.kernel]
    exact fun _ h => h _ (Set.mem_image_of_mem relative l)
  have n := (positive m (RingHom.id ℝ) (sub_ne_zero.mpr e)).ne'
  have d := r.sub y
  have h := Together.metric c d d m
  refine ⟨_,onRails o g,?_,onOval (h.liftNZ s n)⟩
  have x := Together.metric c y d m
  have f : weight m (RingHom.id ℝ) v.pair v.pair=weight m (RingHom.id ℝ) u.pair u.pair := by
    rw [ordinary m p,ordinary m i.2.2,k]
  have j := y.add (Together.scales (((Share.two.mul x).neg).div h s n) d)
  rw [←reaches n f]
  exact j

end
end Three.Oval
