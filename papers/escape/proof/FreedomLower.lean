import FreedomFour

/-! On every noncollinear joint level the projected height is a
bound in addition to the four conserved quantities. Equality precludes
three or more independent constraints on positions. -/
namespace Three.RealPhase.Data.Freedom
noncomputable section
open Restriction
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime) (n : ∃ r∈S, area r≠0)

lemma tri (a : S ⊆ m.shell h ℓ) (w : ∃ r∈S, area r≠0) :
    ∃ i, normalXY i∉equationsOf S := by
  obtain ⟨r,k,t⟩ := w
  obtain ⟨j,b⟩ := exists_coord t
  exact ⟨j,fun e => b ((congrFun (read_area (a k).1) j).symm.trans
    (e _ (Set.mem_image_of_mem _ k)))⟩

lemma four_le (a : S ⊆ m.shell h ℓ) : 4≤(cartEquations S).height := by
  have e : cartEquations (m.shell h ℓ)≤cartEquations S := fun _ g r i => g r (a i)
  rw [←(m.shell_real h ℓ).2.2.2.2]
  exact Ideal.height_mono e

include s p n
theorem lower : (positionEquations S).height+4≤(cartEquations S).height := by
  have v : ∀ r∈S, m.Valid r := fun _ j => (s j).1
  have g := four_le s
  rw [cartesian_count v] at g ⊢
  rw [Tilt.proj_eq v]
  let d := (equationsOf S).height-4
  have z : d+4=(equationsOf S).height := tsub_add_cancel_of_le g
  have k : (equationsOf S).height≤d+1+1+1+1 := by
    rw [←z,show (4:ℕ∞)=1+1+1+1 by norm_num,←add_assoc,←add_assoc,←add_assoc]
  exact (add_le_add_left (Tilt.joint ((same_prime s).mp p) k (level_below s) (tri s n)) _).trans z.le

theorem no_more (u : m.Persists S)
    (k : (cartEquations S).height≤(positionEquations S).height+4) :
    (positionEquations S).height≤2 := by
  by_contra! b
  have v : ∀ r∈S, m.Valid r := fun _ j => (s j).1
  let d := (positionEquations S).height-1
  have f : d≠⊤ := ne_of_lt ((tsub_le_self.trans (position_bound (Tilt.pos_prime s p))).trans_lt
    (lt_top_iff_ne_top.mpr (by simp) : (6:ℕ∞)<⊤))
  have e : d+1=(positionEquations S).height :=
    tsub_add_cancel_of_le ((by norm_num : (1:ℕ∞)≤2).trans b.le)
  have z := (same_prime s).mp p
  have g : Full m h ℓ (equationsOf S) := by
    refine ⟨z,⟨d,f,?_,?_⟩,level_below s,tri s n⟩
    · rw [←Tilt.proj_eq v,e]
    rw [←cartesian_count v,e]
    rw [show (4:ℕ∞)=1+1+1+1 by norm_num,←add_assoc,←add_assoc,←add_assoc] at k
    exact k
  have a := all_moves g ⟨⟨z,le_rfl⟩,fun _ t _ => t.2⟩ v (invariant_set v u)
  rw [←Tilt.proj_eq v] at a
  obtain ⟨r,j,w⟩ := n
  exact b.not_ge (four a w (fun _ h => h r j))

end
end Three.RealPhase.Data.Freedom
