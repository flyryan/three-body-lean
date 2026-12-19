import FibreBranches

/-! A finite union of height-five components admits a single
polynomial on plane directions. A noncollinear state is required
on each component for the converse. -/
namespace Three.RealPhase.Data
noncomputable section
open Restriction MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}

lemma plane_sub {T : Set Snapshot} (u : T ⊆ S) (b : planeRelation S) :
    planeRelation T := by
  obtain ⟨F,n,k⟩ := b
  exact ⟨F,n,fun _ w => k _ (u w)⟩

lemma simultaneous (W : Finset (Ideal CartesianRing))
    (b : ∀ Q∈W, planeRelation (cartPiece S Q)) :
    ∃ F : Normals, atArea F≠0 ∧ ∀ Q∈W, ∀ r∈cartPiece S Q, ∀ t : ℝ, eval (t • area r) F=0 := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp⟩
  | @insert Q W _ ih =>
    obtain ⟨f,n,u⟩ := b _ (Finset.mem_insert_self _ _)
    obtain ⟨g,p,v⟩ := ih (fun _ i => b _ (Finset.mem_insert_of_mem i))
    refine ⟨f*g,by rw [map_mul];exact mul_ne_zero (area_nz n) p,?_⟩
    intro J k r w t
    rw [map_mul]
    rcases Finset.mem_insert.mp k with rfl|i
    · exact mul_eq_zero_of_left (u _ w _) _
    · exact mul_eq_zero_of_right _ (v J i r w t)

lemma plane_union (b : ∀ Q∈(cartEquations S).minimalPrimes, planeRelation (cartPiece S Q)) :
    planeRelation S := by
  classical
  have t := Ideal.finite_minimalPrimes_of_isNoetherianRing _ (cartEquations S)
  obtain ⟨F,n,g⟩ := simultaneous (S:=S) t.toFinset
    (fun Q i => b Q (t.mem_toFinset.mp i))
  obtain ⟨x,y,_,w⟩ := clear_pair n
  rw [eval_area] at w
  refine ⟨F,⟨x,y,w⟩,?_⟩
  intro r k
  obtain ⟨Q,q,z⟩ := cartPiece_cover k
  exact g Q (t.mem_toFinset.mpr q) r z

theorem fifth_pure (a : S ⊆ m.shell h ℓ) (c : m.algebraicOnEnergy h S) (r : S.Nonempty)
    (t : ∀ Q∈(cartEquations S).minimalPrimes, Q.height=5) :
    m.Persists S ↔ ℓ=0 ∧ planeRelation S ∧
      ∀ Q∈(cartEquations S).minimalPrimes, ∃ v∈cartPiece S Q, area v≠0 := by
  constructor
  · intro u
    have w := fun Q q => cartesian_fifth_component a u (Q:=Q) q (t Q q)
    obtain ⟨_,i⟩ := r
    obtain ⟨Q,q,_⟩ := cartPiece_cover i
    exact ⟨(w Q q).1,plane_union (fun J j => (w J j).2.2),fun J j => (w J j).2.1⟩
  rintro ⟨rfl,b,w⟩
  apply (persists_pieces a c).mpr
  intro Q q
  have e := cartPiece_equations a q
  exact position_sufficiency (cartPiece_sub a Q) (by rw [e];exact q.1.1)
    (by rw [e];exact t Q q) (piece_closed a c q) (w Q q) (plane_sub (fun _ k => k.1) b)

end
end Three.RealPhase.Data
