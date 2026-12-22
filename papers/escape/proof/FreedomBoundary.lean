import FreedomHorizontal

/-! Classify every noncollinear prime attaining the least possible
height above its own projection, without a bound on total height. -/
namespace Three.RealPhase.Data
noncomputable section
open Restriction
variable {S : Set Snapshot} {m : Data} {h : ℝ} {ℓ : V ℝ}

lemma four_same (s : S ⊆ m.shell h ℓ) (t : (cartEquations S).height≤4) :
    cartEquations S=cartEquations (m.shell h ℓ) := by
  apply le_antisymm _ (fun _ k _ w => k _ (s w))
  intro f k
  by_contra w
  have b := (extra_five s ⟨f,k,w⟩).trans t
  norm_num at b

lemma Freedom.triple {d f : ℕ∞} (u : d≤f) (v : f≤d+1+1) (n : d≠⊤) :
    f=d ∨ f=d+1 ∨ f=d+1+1 := by
  by_cases e : f=d
  · exact Or.inl e
  have a := (ENat.add_one_le_iff n).mpr (lt_of_le_of_ne u (Ne.symm e))
  by_cases b : f=d+1
  · exact Or.inr (Or.inl b)
  exact Or.inr (Or.inr (le_antisymm v ((ENat.add_one_le_iff (by simp [n])).mpr
    (lt_of_le_of_ne a (Ne.symm b)))))

theorem least_above_positions (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S, area r≠0)
    (k : (cartEquations S).height≤(positionEquations S).height+4) :
    (cartEquations S).height=(positionEquations S).height+4 ∧
    (((positionEquations S).height=0 ∧ cartEquations S=cartEquations (m.shell h ℓ)) ∨
     ((positionEquations S).height=1 ∧ ℓ=0 ∧ planeRelation S) ∨
     ((positionEquations S).height=2 ∧ onePlane S ∧ (ℓ≠0 → ∀ r∈S, Frame.inPlane ℓ r))) := by
  have a := le_antisymm k (Freedom.lower s p n)
  have b := Freedom.no_more s p n u k
  refine ⟨a,?_⟩
  rcases Freedom.triple (d:=0) (f:=(positionEquations S).height) bot_le (by
    rw [show (0:ℕ∞)+1+1=2 by norm_num];exact b) (by simp) with i|i|i
  · exact Or.inl ⟨i,four_same s (by rw [a,i,zero_add])⟩
  · rw [zero_add] at i
    have e := fifth_necessary s p (by rw [a,i];norm_num) u
    exact Or.inr (Or.inl ⟨i,e.1,e.2.2⟩)
  rw [show (0:ℕ∞)+1+1=2 by norm_num] at i
  have e : (cartEquations S).height=6 := by rw [a,i];norm_num
  exact Or.inr (Or.inr ⟨i,six_fixed s p e u (Tilt.two_plane s p e.le u i.ge)⟩)

theorem many_positions_cost (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S, area r≠0)
    (k : 3≤(positionEquations S).height) :
    (positionEquations S).height+5≤(cartEquations S).height := by
  have d := Ideal.height_ne_top (Tilt.pos_prime s p).ne_top
  rw [show (5:ℕ∞)=4+1 by norm_num,←add_assoc]
  apply (ENat.add_one_le_iff (by simp [d])).mpr
  apply lt_of_not_ge
  intro h
  have b := k.trans (Freedom.no_more s p n u h)
  norm_num at b

end
end Three.RealPhase.Data
