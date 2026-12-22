import IsoEqualInvariant

/-! Differentiating length equality twice recovers the speed condition. -/
namespace Three.IsoEqual
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial IsoJets
variable {R : Type} [CommRing R] {φ : Phase →+* R} {m : Data} {h : ℝ} {r q : Snapshot}
  {S : Set Snapshot} {e f : Edge} {n : ℕ} {ℓ : V ℝ}


lemma differentiate (v : m.Invariant (equationsOf S)) {a : Edge → Phase}
    (i : ∀ r∈S,Same (observe (relative r)) a) (b : q∈S) (e f) :
    observe (relative q) (m.derivative (a e))=observe (relative q) (m.derivative (a f)) := by
  have w : a e-a f∈equationsOf S := by
    rintro _ ⟨r,j,rfl⟩
    rw [map_sub,i r j e f,sub_self]
  have k:=v _ w _ (Set.mem_image_of_mem relative b)
  rwa [m.law.sub,map_sub,sub_eq_zero] at k

theorem necessary (v : ∀ r∈S,m.Valid r) (u : m.Invariant (equationsOf S))
    (a : IsoSample.Equal S) (b : q∈S) : test q := by
  have l (r) (i : r∈S) : Same (observe (relative r)) length := by
    intro e f
    rw [square,square,map_pow,map_pow,Jacobi.root_value (v _ i),Jacobi.root_value (v _ i),a _ i e f]
  have p (r) (i : r∈S) : Same (observe (relative r)) rate := by
    intro e f
    have t:=differentiate u l i e f
    rw [dlength,dlength,map_mul,map_mul,map_ofNat] at t
    exact mul_left_cancel₀ two_ne_zero t
  have w : Same (observe (relative q)) invVar := by
    intro e f
    have c := fun j => IsoSample.inverse (observe (relative q)) j
    rw [c,c,IsoSample.base,IsoSample.base,Jacobi.root_value (v _ b),Jacobi.root_value (v _ b),a _ b e f]
  refine (measured (v _ b)).mp ⟨l _ b,p _ b,?_⟩
  intro e f
  have t:=differentiate u p b e f
  rw [drate m w,drate m w,l _ b e f] at t
  exact add_right_cancel t

end
end Three.IsoEqual
