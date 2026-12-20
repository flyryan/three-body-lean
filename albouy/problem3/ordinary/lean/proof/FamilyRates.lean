import FamilyMotion

/-! The unique parent and its child have matching generic velocity
dimensions. At the two stated heights only two cases remain. -/
namespace Three.RealPhase.Data.Family
noncomputable section
open Restriction
variable {m : Data} {S T : Set Snapshot} {h : ℝ} {r : Snapshot} {e : ℕ∞}

theorem seven_match (g : Preserved m h S) (b : planeRelation S)
    (k : (cartEquations S).height=7) (v : parent m h S T) : Matched m h S T 1 := by
  obtain ⟨r,j,w⟩ := g.triangle
  have q : ¬onePlane S := fun a => fixed_no_seven g.level g.prime g.motion a k
  obtain ⟨U,E,_⟩ := varying g b q j w
  have i := E.universal.unique (by simp : (1:ℕ∞)≠⊤) E.toEnlargement
    (v.enlarge (by rw [k];norm_num)) v.rotates
  exact i ▸ E

theorem eight_match (g : Preserved m h S) (b : onePlane S)
    (k : (cartEquations S).height=8) (v : parent m h S T) : Matched m h S T 2 := by
  obtain ⟨r,j,w⟩ := g.triangle
  obtain ⟨U,E,_⟩ := fixed g b j w
  have i := E.universal.unique (by simp : (2:ℕ∞)≠⊤) E.toEnlargement
    (v.enlarge (by rw [k];norm_num)) v.rotates
  exact i ▸ E

theorem matched_counts (g : Preserved m h S) (a : Matched m h S T e)
    (f : e≠⊤) (k : (cartEquations S).height=6+e) :
    ((positionEquations T).height=0 ∧ (positionEquations S).height=e ∧
      algebraicRates T ∧ algebraicRates S ∧ finiteRates T ∧ finiteRates S) ∨
    ((positionEquations T).height=1 ∧ (positionEquations S).height=1+e ∧
      oneFreeRate T ∧ oneFreeRate S) := by
  have v := parent.of_enlargement a.toEnlargement f k
  rcases v.counts with ⟨q,r,w⟩|⟨q,w⟩
  · have z := (a.rates f g.prime).mpr r
    exact Or.inl ⟨q,by rw [a.positions,q,zero_add],r,z,w,rates_finite g.level g.prime z⟩
  have d := (a.velocity f 5).mpr (by rw [a.toEnlargement.at_six f k,q];norm_num)
  exact Or.inr ⟨q,by rw [a.positions,q],w,middle_case g.level g.prime d⟩

end
end Three.RealPhase.Data.Family
