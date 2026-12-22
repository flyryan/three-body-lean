import PlaceTransfer

/-! At fixed energy the three positive lengths determine the kinetic form under specialization. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E : Type} [Field E] {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {φ : Phase →+* E} {r : Snapshot} {t : Edge} {k : Link (φ.comp sc) (RingHom.id ℝ)}

open MvPolynomial

lemma potential (s : m.Valid r)
    (b : ∀ e, k.rel (φ (rootVar e)) (dist r.1.pair e)) :
    k.rel (φ m.U) (observe (relative r) m.U) := by
  have f (e) : k.rel (φ (C (m.term e))) (observe (relative r) (C (m.term e))) := by
    rw [Fibre.term,Fibre.term,Jacobi.root_value s]
    have p : Fibre.scalar (observe (relative r)) (m.coupling e)=m.coupling e := read_scalar s _
    rw [p]
    exact k.div (k.const _) (b e) (r.1.admissible.mpr s.1 e)
  have u (a b : domain) : (C (a+b):Phase)=C a+C b := (C : domain →+* Phase).map_add' a b
  rw [Data.U,u,u,map_add,map_add,map_add,map_add]
  exact k.plus (k.plus (f .x) (f .y)) (f .z)

lemma energy (w : Ruler.At m h ℓ S φ) (s : m.Valid r) (e : m.energy r.1 r.2=h)
    (b : ∀ e, k.rel (φ (rootVar e)) (dist r.1.pair e)) :
    k.rel (weight m (φ.comp sc) (φ ∘ velocity) (φ ∘ velocity))
      (weight m (RingHom.id ℝ) r.2.pair r.2.pair) := by
  have a := w.energy
  have i := (read_energy s).trans e
  rw [Data.H,map_sub] at a i
  rw [atWeight w,map_mul,ordinary m s.2.2,←read_T s,eq_add_of_sub_eq a,eq_add_of_sub_eq i]
  exact k.times (k.const _) (k.plus (k.const _) (potential s b))

end
end Three.Place
