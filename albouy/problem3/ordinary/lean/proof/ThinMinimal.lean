import SixFieldFinal

/-! Every sufficiently constrained invariant prime lies over one that is stable under all scalar variations. -/
namespace Three.Thin
noncomputable section
open Symmetry RealPhase RealPhase.Data _root_.Three.SixField
variable {m : Data} {h η : ℝ} {ℓ : V ℝ} {δ : ℝ → ℝ} {D : Phase → Phase}
  {P J : Ideal Phase} {S : Set Snapshot}
  {Q : Ideal Phase} {n : ℕ} {r : Snapshot}


def fixed (m : Data) (h : ℝ) (ℓ : V ℝ) (P : Ideal Phase) :=
  ∀ (η : ℝ) (δ : ℝ → ℝ) (D : Phase → Phase),
    Parameter.Large η δ → SixField.frozen m h ℓ δ → m.Transformation δ 0 0 0 0 D → Maintains D P

structure exceptional (m : Data) (h : ℝ) (ℓ : V ℝ) (P : Ideal Phase) : Prop where
  prime : P.IsPrime
  size : 6≤P.height
  onLevel : m.joint h ℓ≤P
  invariant : m.Invariant P
  restriction : ℓ≠0 ∨ Horizontal P

lemma down (k : exceptional m h ℓ P) (u : ¬fixed m h ℓ P) :
    ∃ Q : Ideal Phase, exceptional m h ℓ Q ∧ Q<P ∧ P.height=Q.height+1 := by
  unfold fixed at u
  push Not at u
  obtain ⟨η,δ,D,d,b,a,n⟩ := u
  let s : m.Sweep h ℓ D P := ⟨a.change,level a b k.onLevel,fun _ _ _ => SixField.transverse d a⟩
  let Q := core a.law P
  have j : Q.IsPrime := core_prime sc a.law k.prime
  have r : Q<P := lt_of_le_not_ge (core_le _ _) fun f =>
    n (fun _ v => core_le _ P (core_stable a.law P _ (f v)))
  have e : P.height=Q.height+1 := s.height k.prime n
  have t : 6<P.height := lt_of_le_of_ne k.size fun v =>
    n (stable d a k.prime v.symm k.onLevel k.invariant b k.restriction)
  have z : 6≤Q.height := by
    rw [e] at t
    let := phase_noetherian
    exact (ENat.lt_add_one_iff (Ideal.height_ne_top j.ne_top)).mp t
  obtain ⟨_,w⟩ := a.change.bracket
  have i : m.Invariant Q := preserve a.law k.invariant w
  exact ⟨Q,⟨j,z,s.level,i,k.restriction.imp_right (fun l x y f => l x y (r.le f))⟩,r,e⟩

lemma reach (k : exceptional m h ℓ P) (b : P.height≤n) :
    ∃ Q≤P, exceptional m h ℓ Q ∧ fixed m h ℓ Q := by
  induction n generalizing P with
  | zero =>
    have t := k.size.trans b
    norm_num at t
  | succ n ih =>
    by_cases g : fixed m h ℓ P
    · exact ⟨P,le_rfl,k,g⟩
    obtain ⟨Q,j,v,e⟩ := down k g
    have u : Q.height ≤ n := by
      rw [e,Nat.cast_succ] at b
      exact (ENat.add_le_add_iff_right (show (1:ℕ∞)≠⊤ by simp)).mp b
    obtain ⟨T,l,t,y⟩ := ih j u
    exact ⟨T,l.trans v.le,t,y⟩

theorem lower (k : exceptional m h ℓ P) :
    ∃ Q≤P, exceptional m h ℓ Q ∧ fixed m h ℓ Q := by
  let := phase_noetherian
  exact reach k (ENat.natCast_toNat (Ideal.height_ne_top k.prime.ne_top)).ge

end
end Three.Thin
