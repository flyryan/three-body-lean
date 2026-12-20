import PlaceArms

/-! Positive lengths on both sides of the specialization. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E : Type} [Field E] {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {φ : Phase →+* E} {r : Snapshot} {t : Edge} {k : Link (φ.comp sc) (RingHom.id ℝ)}
  {W T : V ℝ}


lemma model (w : Ruler.At m h ℓ S φ) (a : Match m t S) (l : S.Nonempty) :
    Wing (φ (rootVar t)) (2*φ (rootVar (Axial.left t))) (Axial.H t (φ ∘ position)) := by
  refine wingOf (L:=fun i => φ (rootVar i)) (radius _ _) ?_ (base2 φ) (twins w a)
  obtain ⟨r,i⟩ := l
  have v := w.valid r i
  intro j
  have e : φ (rootVar t+2*rootVar (Axial.left t))=0 := by rw [map_add,map_mul,map_ofNat];exact j
  have k := (w.vanishes _).mp e _ (Set.mem_image_of_mem relative i)
  rw [map_add,map_mul,map_ofNat,Jacobi.root_value v,Jacobi.root_value v] at k
  exact (add_pos (Place.positive v _) (mul_pos two_pos (Place.positive v _))).ne' k

lemma lengths (w : Ruler.At m h ℓ S φ) (a : Match m t S)
    (i : k.rel (φ (rootVar t)) (dist r.1.pair t))
    (j : k.rel (2*φ (rootVar (Axial.left t))) (2*dist r.1.pair (Axial.left t)))
    (e : dist r.1.pair (Axial.left t)=dist r.1.pair (Axial.right t)) :
    ∀ ix, k.rel (φ (rootVar ix)) (dist r.1.pair ix) := by
  have l : k.rel (φ (rootVar (Axial.left t))) (dist r.1.pair (Axial.left t)) := by
    have b := k.div j k.two two_ne_zero
    rwa [mul_div_cancel_left₀ _ (k.nz k.two two_ne_zero),mul_div_cancel_left₀ _ two_ne_zero] at b
  intro ix
  have h : ix=t ∨ ix=Axial.left t ∨ ix=Axial.right t := by cases t <;> cases ix <;> decide
  rcases h with rfl|rfl|rfl
  · exact i
  · exact l
  rw [←twins w a,←e]
  exact l

end
end Three.Place
