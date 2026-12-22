import JacobiVertical

/-! The real invariant ideal supplies physical time, while the velocity
freedom supplies a second, independent derivation. The equalities at the
generic point are identities on all real members. -/
namespace Three.Jacobi
noncomputable section
open Umbilic RealPhase RealPhase.Fibre
variable {E : Type} [Field E] {m : Data} {h : ℝ} {S : Set Snapshot} {φ : Phase →+* E}

open RealPhase.Data RealPhase.Data.Restriction

theorem time [CharZero E] (s : S ⊆ m.shell h 0) (u : m.Persists S)
    (k : RingHom.ker φ=equationsOf S) :
    ∃ F, Fibre.Orbit m h φ F := by
  have e (x) : φ x=0 ↔ x∈equationsOf S := by rw [←RingHom.mem_ker,k]
  have b : Rule φ (φ ∘ m.derivative) := m.law.post φ
  have d := invariant_set (m:=m) (fun _ i => (s i).1) u
  obtain ⟨F,f,t⟩ := (descend b (fun x v => (e _).mpr (d x ((e _).mp v)))).total
  obtain ⟨q,r⟩ := joint_le.mp (level_below s)
  refine ⟨F,f,fun x => t _ _ ⟨x,rfl,rfl⟩,?_,?_⟩
  · funext l
    have a := (e _).mpr (r l)
    rw [map_sub,Pi.zero_apply,map_zero,map_zero,sub_zero] at a
    exact a
  have a := (e _).mpr q
  rw [map_sub,sub_eq_zero] at a
  exact a

theorem equal_sides (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (b : ∃ r∈S, area r≠0)
    (l : Shape.lengths S) (n : ¬algebraicRates S) :
    ∃ e j : Edge, e≠j ∧ opposite m e=opposite m j ∧
      ∀ r∈S, dist r.1.pair e=dist r.1.pair j := by
  have v : ∀ r∈S, m.Valid r := fun _ i => (s i).1
  have pp := (same_prime s).mp p
  obtain ⟨U,k,a⟩ := generic (W:=relative '' S) pp
  change RingHom.ker (germAt U)=equationsOf S at k
  obtain ⟨Z,z,w,d⟩ := vertical v k n
  obtain ⟨F,o⟩ := time s u k
  obtain ⟨e,j,i,y,x⟩ := cartesian (germ_roots U) o (fun i => a _ (pos_root v i))
    (triangle v k b) (lengths v k l) z w d
  have t : rootVar e-rootVar j∈equationsOf S := by
    rw [←k,RingHom.mem_ker,map_sub,x,sub_self]
  refine ⟨e,j,i,y,?_⟩
  intro r h
  have f := t _ (Set.mem_image_of_mem relative h)
  rwa [map_sub,root_value (v r h),root_value (v r h),sub_eq_zero] at f

#print axioms equal_sides

end
end Three.Jacobi
