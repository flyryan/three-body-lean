import FibrePieces

/-! Each physical Cartesian component persists separately.
This avoids a purity assumption for the necessity direction. -/
namespace Three.RealPhase.Data
noncomputable section
open Restriction MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {Q : Ideal CartesianRing}

lemma piece_closed (a : S ⊆ m.shell h ℓ) (c : m.algebraicOnEnergy h S)
    (q : Q∈(cartEquations S).minimalPrimes) : m.algebraicOnEnergy h (cartPiece S Q) := by
  obtain ⟨n,f,t⟩ := finite_ordinary (cartPiece S Q)
  refine ⟨n,f,?_⟩
  intro r v
  rw [←t,ordinaryZeros,cartPiece_equations a q]
  refine ⟨fun k => ⟨(a k.1).2.1,k.2⟩,?_⟩
  rintro ⟨e,b⟩
  have u : ∀ r∈S, m.Valid r := fun _ k => (a k).1
  exact ⟨(cartesian_exact u (h:=h) (fun _ k => (a k).2.1) (physical_closed a c) v).mpr
    ⟨e,fun _ k => b _ (q.1.2 k)⟩,b⟩

lemma cartPiece_cover {r} (v : r∈S) :
    ∃ Q∈(cartEquations S).minimalPrimes, r∈cartPiece S Q := by
  have k : cartEquations S≤RingHom.ker (eval (cartVars r)) := fun _ b => b r v
  have := RingHom.ker_isPrime (eval (cartVars r))
  obtain ⟨Q,q,l⟩ := Ideal.exists_minimalPrimes_le k
  exact ⟨Q,q,v,fun _ b => l b⟩

lemma persists_pieces (a : S ⊆ m.shell h ℓ) (c : m.algebraicOnEnergy h S) :
    m.Persists S ↔ ∀ Q∈(cartEquations S).minimalPrimes, m.Persists (cartPiece S Q) := by
  constructor
  · intro u Q q
    have b := cartPiece_sub a Q
    have v : ∀ r∈S, m.Valid r := fun _ k => (a k).1
    have l : ∀ r∈cartPiece S Q, m.Valid r := fun _ k => (b k).1
    apply (set_iff l (physical_closed b (piece_closed a c q))).mpr
    obtain ⟨P,p,_,t⟩ := piece_lift a q
    rw [←t,piece_equations p]
    exact stable_prime sc m.law (invariant_set v u) p
  · intro u I x v d s t i j b
    obtain ⟨Q,q,k⟩ := cartPiece_cover b
    exact (u Q q d i j k).1

theorem cartesian_fifth_component (a : S ⊆ m.shell h ℓ) (u : m.Persists S)
    (q : Q∈(cartEquations S).minimalPrimes) (t : Q.height=5) :
    ℓ=0 ∧ (∃ r∈cartPiece S Q, area r≠0) ∧ planeRelation (cartPiece S Q) := by
  obtain ⟨P,p,w,g⟩ := piece_lift a q
  have i : P.height=5 := by rw [←cart_height P,w,t]
  obtain ⟨z,e,F,_,b,c,_⟩ := component_plane a u p i
  obtain ⟨x,y,_,d⟩ := clear_pair b
  rw [eval_area] at d
  rw [←g]
  exact ⟨z,e,F,⟨x,y,d⟩,c⟩

end
end Three.RealPhase.Data
