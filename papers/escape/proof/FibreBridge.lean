import FibreOpen

/-! A transfer principle for comparing coordinates. The two hypotheses
only compare what a derivation fixes. They require no choice of a
rational parametrization and no prior dimension estimate. -/
namespace Three.RealPhase.Fibre
noncomputable section
open ZPlane ZPlane.UV
variable {E k L : Type} [Field E] [CharZero E] [Field k] [Field L] [CharZero L]
   {φ : Phase →+* E} {ι : k →+* L} {P : Body L} {σ : UV L →+* E} {F : E → E}

theorem transfer (M : P.Model ι.range) (s : P.Solution ι.range σ F)
    (h : Horizontal (RingHom.ker φ))
    (base : ∀ Z : E → E, Law Z → (Fixes φ Z ↔ ∀ a : L, Z (σ (c a))=0))
    (rates : ∀ Z : E → E, Law Z → Fixes φ Z →
      ((∀ i, Z (φ (velocity i))=0) ↔
       Z (σ UV.U)=0 ∧ Z (σ UV.V)=0 ∧ Z (F (σ (c P.y)))=0 ∧ Z (F (σ (c P.d)))=0)) :
    (RingHom.ker φ).height ≤ 4 ∨ 6 ≤ (RingHom.ker φ).height := by
  rcases s.velocities M with t|t
  · left
    obtain ⟨A,d,f,x,y⟩ := Body.independent_changes t 1 0
    obtain ⟨B,e,g,_,w⟩ := Body.independent_changes t 0 1
    exact two h (fun Z z r a => ((rates Z z r).mp a).1)
      (fun Z z r a => ((rates Z z r).mp a).2.1)
      d ((base _ d).mpr f) x y e ((base _ e).mpr g) w
  · right
    exact frozen (fun Z z a => (rates Z z a).mpr (t Z z ((base Z z).mp a)))

set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 500000 in
omit [CharZero E] in
lemma fixes_iff {Z : E → E} (z : Law Z) :
    Fixes φ Z ↔ (∀ b, Z (φ (sc b))=0) ∧ ∀ i, Z (φ (position i))=0 := by
  refine ⟨fun h => ⟨fun _ => h _,fun _ => h _⟩,?_⟩
  rintro ⟨b,x⟩
  let d : Rule φ (Z ∘ φ) := z.pre φ
  have c (p) : MvPolynomial.C (pos p)∈d.ker := by
    induction p using MvPolynomial.induction_on with
    | C a => exact b a
    | add p q hp hq => rw [map_add,map_add];exact d.ker.add_mem hp hq
    | mul_X p i hp => rw [map_mul,map_mul];exact d.ker.mul_mem hp (x i)
  have s := var_zero d x
  exact induction_domain (B:=d.ker.comap MvPolynomial.C) c s (fun e => inv_zero d (s e))

end
end Three.RealPhase.Fibre
