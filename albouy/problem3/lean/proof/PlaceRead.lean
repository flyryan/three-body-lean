import PlaceAlign

/-! Testing real polynomial equations on six chosen coordinates at the generic point. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E : Type} [Field E] {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {φ : Phase →+* E} {r : Snapshot} {t : Edge} {k : Link (φ.comp sc) (RingHom.id ℝ)}
  {W T : V ℝ}

open MvPolynomial


lemma mapped (φ : Phase →+* E) (b : Idx → Phase) (p : R) :
    φ (eval₂ sc b p)=eval₂ (φ.comp sc) (φ ∘ b) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C,eval₂_C];rfl
  | add p q i j => rw [eval₂_add,map_add,eval₂_add,i,j]
  | mul_X p i h => rw [eval₂_mul,eval₂_X,map_mul,h,eval₂_mul,eval₂_X];rfl

lemma phase (w : Ruler.At m h ℓ S φ) (b : Idx → Phase) (p : R) :
    eval₂ (φ.comp sc) (φ ∘ b) p=0 ↔
      ∀ r∈S, eval (observe (relative r) ∘ b) p=0 := by
  have e (r) (i : r∈S) :
      observe (relative r) (eval₂ sc b p)=eval (observe (relative r) ∘ b) p := by
    rw [mapped,show (observe (relative r)).comp sc=RingHom.id ℝ from
      RingHom.ext (read_scalar (w.valid r i))]
    rfl
  rw [←mapped,w.vanishes]
  constructor
  · intro a r i
    rw [←e _ i]
    exact a _ (Set.mem_image_of_mem relative i)
  rintro l _ ⟨r,i,rfl⟩
  exact (e r i).trans (l r i)

lemma baseLink {c : ℝ →+* E} {x : Idx → E} {q : Point}
    (g : ∀ f : R, eval₂ c x f=0 → eval q f=0) :
    ∃ L : Link c (RingHom.id ℝ), L.vec x q := by
  let f : R →+* E := eval₂Hom c x
  have h : RingHom.ker f≤RingHom.ker (eval q) := fun p i => g p i
  have a (r) : Share f (eval q) (c r) ((RingHom.id ℝ) r) := by
    have e := Share.common f (eval q) (C r)
    simpa only [f,eval₂Hom_C,eval_C,RingHom.id_apply] using e
  refine ⟨Link.ofShare h a,fun i => ?_⟩
  have e := Share.common f (eval q) (X i)
  rw [show f (X i)=x i from eval₂Hom_X' _ _ _,eval_X] at e
  exact e

end
end Three.Place
