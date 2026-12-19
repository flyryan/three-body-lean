import PlaceCone

/-! Twice the common arm length and the right triangle identity for every choice of base. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E : Type} [Field E] {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {φ : Phase →+* E} {r : Snapshot} {t : Edge} {k : Link (φ.comp sc) (RingHom.id ℝ)}
  {W T : V ℝ}


lemma parallelogram {E : Type} [CommRing E] (t : Edge) (q : Idx → E) :
    B t q ⋆₃ B t q+Axial.H t q ⋆₃ Axial.H t q=
      2*(B (Axial.left t) q ⋆₃ B (Axial.left t) q+B (Axial.right t) q ⋆₃ B (Axial.right t) q) := by
  cases t <;> simp only [Axial.left,Axial.right,B,Axial.H,sides,dot_add,add_dot,sub_dot,dot_sub] <;> ring

lemma wingOf {q : Idx → E} {L : Edge → E}
    (n : L t≠0) (g : L t+2*L (Axial.left t)≠0)
    (p : ∀ i, L i*L i=B i q ⋆₃ B i q) (e : L (Axial.left t)=L (Axial.right t)) :
    Wing (L t) (2*L (Axial.left t)) (Axial.H t q) := by
  refine ⟨n,g,?_⟩
  have x := parallelogram t q
  rw [←p,←p,←p,←e] at x
  linear_combination -x

lemma positive (s : m.Valid r) (t : Edge) : 0<RealPhase.dist r.1.pair t :=
  lt_of_le_of_ne (Real.sqrt_nonneg _) (r.1.admissible.mpr s.1 t).symm

lemma actual (s : m.Valid r) (e : dist r.1.pair (Axial.left t)=dist r.1.pair (Axial.right t)) :
    Wing (dist r.1.pair t) (2*dist r.1.pair (Axial.left t)) (Axial.H t r.1.pair) := by
  apply wingOf (positive s t).ne' (add_pos (positive s _) (mul_pos two_pos (positive s _))).ne' _ e
  intro i
  rw [←pow_two,Axial.length];rfl

lemma twins (w : Ruler.At m h ℓ S φ) (a : Match m t S) :
    φ (rootVar (Axial.left t))=φ (rootVar (Axial.right t)) := by
  rw [←sub_eq_zero,←map_sub,w.vanishes]
  rintro _ ⟨r,i,rfl⟩
  rw [map_sub,Jacobi.root_value (w.valid r i),Jacobi.root_value (w.valid r i),a.dist r i,sub_self]

end
end Three.Place
