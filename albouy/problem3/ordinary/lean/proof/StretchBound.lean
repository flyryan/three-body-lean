import StretchGravity

/-! Every nonempty preserved prime family has at least one free position coordinate. This also holds on a single ordinary arc. -/
namespace Three.Stretch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge} {j : Bool}


open MvPolynomial

lemma moving (v : ∀ x∈S, m.Valid x) (u : m.Invariant (equationsOf S))
    (a : r∈S) : positionEquations S<RingHom.ker (eval r.1.pair) := by
  apply lt_of_le_not_ge (fun _ i => i r a)
  intro b
  have y (i : Idx) : position i-sc (r.1.pair i)∈equationsOf S := by
    have f : X i-C (r.1.pair i)∈positionEquations S :=
      b (by rw [RingHom.mem_ker,map_sub,eval_X,eval_C,sub_self])
    rw [Tilt.proj_eq v] at f
    have k : embedQ (X i-C (r.1.pair i))∈equationsOf S := f
    rw [map_sub] at k
    exact k
  have z (i : Idx) : velocity i∈equationsOf S := by
    have k := u _ (y i)
    rw [m.law.sub,m.dsc,sub_zero,show m.derivative (position i)=velocity i from m.Dq i] at k
    exact k
  apply apart_force m (v r a).1
  rw [←read_a (v r a)]
  funext i
  exact u _ (z i) _ (Set.mem_image_of_mem relative a)

theorem bound (v : ∀ x∈S, m.Valid x) (u : m.Invariant (equationsOf S))
    (p : (positionEquations S).IsPrime) (q : (cartEquations S).IsPrime) (a : S.Nonempty) :
    (positionEquations S).height≤5 ∧ (cartEquations S).height≤11 := by
  obtain ⟨r,i⟩ := a
  have k := moving v u i
  have b : (RingHom.ker (eval r.1.pair)).IsPrime := RingHom.ker_isPrime _
  have e : (positionEquations S).height≤5 := by
    apply (ENat.add_le_add_iff_right (by simp : (1:ℕ∞)≠⊤)).mp
    rw [show (5:ℕ∞)+1=6 by norm_num]
    exact (Ideal.height_add_one_le_of_lt_of_isPrime k).trans (Freedom.position_bound b)
  exact ⟨e,(Freedom.bound q).trans ((add_le_add_left e 6).trans (by norm_num))⟩

end
end Three.Stretch
