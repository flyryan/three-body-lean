import StretchVelocity

/-! One free velocity coordinate forces at most four position equations and at most nine total equations in the straight and mirror classes. -/
namespace Three.Stretch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge} {j : Bool}


lemma available (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (a : Ruler.Straight S ∨ m.isosceles S) :
    ∃ t, Axes t S ∧ (Ruler.Straight S ∨ Match m t S) := by
  by_cases z : Ruler.Straight S
  · obtain ⟨r,i⟩ := has_snapshot ((same_prime s).mp p)
    obtain ⟨t,b⟩ := Ruler.selected (s i).1
    have f := z.fixed s (first_order (fun _ l => (s l).1) u)
    exact ⟨t,⟨⟨r,i,b⟩,fun _ j =>
      Ruler.axes (Ruler.x_ne (s j).1) (z _ j) (f _ j).2.1 (f _ j).2.2 t⟩,Or.inl z⟩
  have b : ∃ r∈S, area r≠0 := by by_contra! g;exact z g
  obtain ⟨t,v⟩ := Axial.choose.mp (a.resolve_left z)
  exact ⟨t,axes b s v,Or.inr v⟩

lemma rateLimit (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (n : ¬algebraicRates S) :
    (cartEquations S).height≤(positionEquations S).height+5 := by
  have v := Ideal.height_ne_top (Tilt.pos_prime s p).ne_top
  have l := lt_of_le_of_ne (Freedom.bound p) (fun e => n ((rates_iff p).mp e))
  rw [show (6:ℕ∞)=5+1 by norm_num,←add_assoc] at l
  exact (ENat.lt_add_one_iff (by simp [v])).mp l

theorem count (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (a : Ruler.Straight S ∨ m.isosceles S) (n : ¬algebraicRates S) :
    (positionEquations S).height≤4 ∧ (cartEquations S).height≤9 := by
  obtain ⟨t,z,_⟩ := available s p u a
  obtain ⟨r,i,g⟩ := z.witness
  have y : fills t (fun j => Axial.axis t j r.1.pair) S := fun f k => z.scales s p u n f k r i
  have l := upper (Tilt.pos_prime s p) g y
  exact ⟨l,(rateLimit s p n).trans ((add_le_add_left l 5).trans (by norm_num))⟩

end
end Three.Stretch
