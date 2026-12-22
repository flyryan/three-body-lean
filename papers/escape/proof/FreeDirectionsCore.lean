import FreeDirectionsLow

/-! Scalar variations descend while keeping the entire family of real points. -/
namespace Three.FreeDirections
noncomputable section
open Symmetry RealPhase RealPhase.Data RealPhase.Data.Restriction _root_.Three.SixField
variable {m : Data} {h : ℝ} {P J Q : Ideal Phase} {T S : Set Snapshot} {r : Snapshot} {n : ℕ}


lemma down (f : Free m h T) (k : Reached m h T P) (u : ¬Thin.fixed m h 0 P) :
    ∃ Q : Ideal Phase, Reached m h T Q ∧ Q < P ∧ P.height = Q.height + 1 := by
  unfold Thin.fixed at u
  push Not at u
  obtain ⟨η,δ,D,d,b,a,n⟩ := u
  let s : m.Sweep h 0 D P := ⟨a.change,level a b k.onLevel,fun _ _ _ => SixField.transverse d a⟩
  let Q := core a.law P
  have j : Q.IsPrime := core_prime sc a.law k.prime
  have r : Q < P := lt_of_le_not_ge (core_le _ _) fun f =>
    n (fun _ v => core_le _ P (core_stable a.law P _ (f v)))
  have e : P.height = Q.height + 1 := s.height k.prime n
  obtain ⟨_,w⟩ := a.change.bracket
  have i : m.Invariant Q := preserve a.law k.invariant w
  exact ⟨Q,keep f k j s.level i r.le e,r,e⟩

lemma reach (f : Free m h T) (k : Reached m h T P) (b : P.height ≤ n) :
    ∃ Q ≤ P, Reached m h T Q ∧ Thin.fixed m h 0 Q := by
  induction n generalizing P with
  | zero =>
    have t := k.size.trans b
    norm_num at t
  | succ n ih =>
    by_cases g : Thin.fixed m h 0 P
    · exact ⟨P,le_rfl,k,g⟩
    obtain ⟨Q,j,v,e⟩ := down f k g
    have u : Q.height ≤ n := by
      rw [e,Nat.cast_succ] at b
      exact (ENat.add_le_add_iff_right (show (1:ℕ∞) ≠ ⊤ by simp)).mp b
    obtain ⟨T,l,t,y⟩ := ih j u
    exact ⟨T,l.trans v.le,t,y⟩

theorem lower (f : Free m h T) (k : Reached m h T P) :
    ∃ Q ≤ P, Reached m h T Q ∧ Q = descended m h 0 Q := by
  let := phase_noetherian
  obtain ⟨Q,z,g,a⟩ := reach f k (ENat.natCast_toNat (Ideal.height_ne_top k.prime.ne_top)).ge
  exact ⟨Q,z,g,Thin.descent a⟩

end
end Three.FreeDirections
