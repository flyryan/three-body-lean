import TraceAxis

/-! Inside a fixed plane on a zero-angular-momentum level, one
additional equation is impossible. Rotate about an axis in that
plane and apply the height-six theorem to the enlarged family. -/
namespace Three.RealPhase.Data
noncomputable section
open Restriction Symmetry
variable {m : Data} {ω ℓ : V ℝ} {D : Phase → Phase} {h : ℝ} {S : Set Snapshot}

lemma Trace.contradiction (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (t : (cartEquations S).height=6) (u : m.Persists S)
    (a : m.Spin ω D) (k : Maintains D (equationsOf S))
    (w : ω≠0) (b : ∀ r∈S, ω ⋆₃ area r=0) : False := by
  obtain ⟨r,j,y⟩ := six_triangle s p t.le u
  have z := Trace.orthogonal_cross w y (b r j)
  have f : Frame.dot (ω ×₃ area r) normalXY∈equationsOf S := by
    rintro _ ⟨x,g,rfl⟩
    obtain ⟨c,i⟩ := Directions.common s u p t (Trace.longitude w b) j y _ g
    rw [Frame.read_dot (s g).1,read_area (s g).1,i,dot_mul,cross_dot_r,mul_zero]
  have e := k _ f _ (Set.mem_image_of_mem _ j)
  rw [a.read_turn (s j).1 (Directions.spin_normal a),read_area (s j).1] at e
  exact (norm_positive z).ne' e

theorem fixed_lower (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (q : onePlane S) : 6≤(cartEquations S).height := by
  obtain ⟨n,w,k⟩ := q
  rw [cartesian_count (m:=m) (fun _ r => (s r).1)]
  exact Flat.lower ((same_prime s).mp p) w (Flat.below s k)

theorem fixed_no_seven (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (q : onePlane S) : (cartEquations S).height≠7 := by
  intro t
  obtain ⟨n,v,g⟩ := q
  obtain ⟨ω,z,k,i⟩ := Trace.active s p v g
  obtain ⟨D,a⟩ := m.spin ω
  obtain ⟨T,_,j,b,d,r,f,l⟩ := a.extend s (cross_zero _) u p (i D a)
  have y : (cartEquations T).height=6 := by
    have e : (cartEquations T).height+1=6+1 := by rw [←r,t];norm_num
    exact le_antisymm ((ENat.add_le_add_iff_right (by simp)).mp e.le)
      ((ENat.add_le_add_iff_right (by simp)).mp e.ge)
  apply Trace.contradiction j d y b a l z
  apply Trace.carry a s j f
  intro x e
  obtain ⟨c,hx⟩ := Restriction.parallel v (g x e)
  rw [hx,dot_mul,k,mul_zero]

theorem fixed_gap (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (q : onePlane S) :
    (cartEquations S).height=6 ∨ 8≤(cartEquations S).height := by
  by_cases t : (cartEquations S).height=6
  · exact .inl t
  right
  have b : 7≤(cartEquations S).height :=
    (ENat.add_one_le_iff (by simp : (6:ℕ∞)≠⊤)).mpr (lt_of_le_of_ne (fixed_lower s p q) (Ne.symm t))
  exact (ENat.add_one_le_iff (by simp : (7:ℕ∞)≠⊤)).mpr
    (lt_of_le_of_ne b (Ne.symm (fixed_no_seven s p u q)))

end
end Three.RealPhase.Data
