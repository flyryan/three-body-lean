import VelocityFinal

/-! If every infinitesimal change fixing the position algebra is
zero on the velocities, six independent equations are necessary.
The ambient field may contain additional elements. -/
namespace Three.RealPhase.Fibre
noncomputable section
open Symmetry MvPolynomial
variable {E : Type*} [Field E] {φ : Phase →+* E}
  {Z : E → E} {P : Ideal Phase}

def Fixes (φ : Phase →+* E) (Z : E → E) := ∀ a : domain, Z (φ (C a))=0

lemma vLaw (i : Idx) : Law (fun p : Phase => pderiv i p) := by
  constructor <;> intro p q
  · rw [map_add]
  · simp only [pderiv_mul,RingHom.id_apply]

def single (i : Idx) : Subring Phase where
  carrier := {x | ∀ j, j≠i → pderiv j x=0}
  one_mem' := by intro j _;simp
  zero_mem' := by intro j _;simp
  add_mem' := by
    intro x y h k j n
    rw [map_add,h j n,k j n,zero_add]
  neg_mem' := by
    intro x h j n
    rw [map_neg,h j n,neg_zero]
  mul_mem' := by
    intro x y h k j n
    rw [pderiv_mul,h j n,k j n,mul_zero,zero_mul,add_zero]

def Detected (P : Ideal Phase) (i : Idx) : Prop :=
  ∃ f∈single i, f∈P ∧ pderiv i f∉P

lemma detected [CharZero E] (i : Idx)
    (h : ∀ Z, Law Z → Fixes φ Z → Z (φ (velocity i))=0) :
    Detected (RingHom.ker φ) i := by
  by_contra n
  let f := (single i).subtype
  have d := ((vLaw i).post φ).pre f
  have a (x : single i) (e : (φ.comp f) x=0) : φ (pderiv i (f x))=0 := by
    by_contra r
    exact n ⟨_,x.property,e,r⟩
  obtain ⟨Z,z,k⟩ := (descend d a).total
  have r (x : Phase) (u : x∈single i) : Z (φ x)=φ (pderiv i x) :=
    k _ _ ⟨⟨x,u⟩,rfl,rfl⟩
  have b : Fixes φ Z := by
    intro t
    rw [r _ (by intro j _;simp),pderiv_C,map_zero]
  have v := h Z z b
  rw [velocity,r _ (fun j e => pderiv_X_of_ne (Ne.symm e)),pderiv_X_self,map_one] at v
  exact one_ne_zero v

lemma count (I : Finset Idx) (p : P.IsPrime) (a : ∀ i∈I, Detected P i) :
    I.card ≤ P.height := by
  induction I using Finset.induction_on generalizing P with
  | empty => simp
  | @insert i I hi ih =>
    obtain ⟨x,_,e,b⟩ := a i (Finset.mem_insert_self _ _)
    have c := core_prime sc (vLaw i) p
    have w := proper_core (vLaw i) e b
    have u := ih c (by
      intro j k
      obtain ⟨y,l,r,t⟩ := a j (Finset.mem_insert_of_mem k)
      have ne : i≠j := fun h => hi (h.symm ▸ k)
      exact ⟨y,l,core_fixed (vLaw i) (l i ne) r,fun h => t (w.le h)⟩)
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    exact (add_le_add_left u 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime w)

theorem frozen [CharZero E]
    (h : ∀ Z, Law Z → Fixes φ Z → ∀ i, Z (φ (velocity i))=0) :
    6 ≤ (RingHom.ker φ).height := by
  have r := count Finset.univ (RingHom.ker_isPrime φ) (fun i _ =>
    detected i (fun Z z f => h Z z f i))
  simpa [Idx] using r

end
end Three.RealPhase.Fibre
