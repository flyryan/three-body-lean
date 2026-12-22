import AspectPhysical

/-! Outside isosceles symmetry the third position condition or eighth phase condition forces generic finiteness. -/
namespace Three.Aspect
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
open RealPhase.Fibre RealPhase.Data.Frame


theorem small (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S, area r≠0) (b : ¬m.isosceles S)
    (a : ¬algebraicRates S) :
    (positionEquations S).height≤2 ∧ (cartEquations S).height≤7 := by
  rcases rate_trichotomy s p u n with ⟨i,y⟩|⟨i,_,_⟩|⟨_,h,_⟩
  · rw [i]
    rcases y with ⟨k,_⟩|⟨k,_⟩|⟨k,_⟩ <;> rw [k] <;> norm_num
  · rcases (classify s p u n b i).2.2.2 with ⟨_,_,j,k⟩|⟨_,_,j,k⟩ <;>
      rw [j,k] <;> norm_num
  exact (a h).elim

theorem finite (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S, area r≠0) (b : ¬m.isosceles S)
    (e : 3≤(positionEquations S).height ∨ 8≤(cartEquations S).height) :
    (cartEquations S).height=(positionEquations S).height+6 ∧
      algebraicRates S ∧ finiteRates S := by
  have t : algebraicRates S := by
    by_contra y
    obtain ⟨j,k⟩ := small s p u n b y
    rcases e with z|z
    · exact (by norm_num : ¬(3:ℕ∞)≤2) (z.trans j)
    exact (by norm_num : ¬(8:ℕ∞)≤7) (z.trans k)
  exact ⟨(rates_iff p).mpr t,t,rates_finite s p t⟩

end
end Three.Aspect
