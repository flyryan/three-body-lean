import GramDistanceFree

/-! If there is no mutual distance equation, an ordinary zero
angular momentum arc has just three possible height pairs. -/
namespace Three.RealPhase.Data.Shape
noncomputable section
open Trace Restriction
variable {m : Data} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}

theorem counts_free (c : m.CartesianMotion I p v) (j : s∈I)
    (l : m.angular (p s) (v s)=0) (d : ¬lengths (Trace.arc I p v)) :
    let S := Trace.arc I p v
    let k := (cartEquations S).height
    let a := (positionEquations S).height
    (k=6 ∧ a=2) ∨
      (((k=8 ∧ a=2) ∨ (k=9 ∧ a=3)) ∧ algebraicRates S ∧ finiteRates S) := by
  dsimp only
  obtain ⟨q,b⟩ := arc_zero c j l
  have g := Trace.at_level c j
  have w := arc_prime c j
  have e := Tilt.rank g w q
  rcases b with t|t
  · have y := Trace.counts c j l (t.le.trans (by norm_num))
    exact Or.inl (y.resolve_right (fun a => by have x := a.1;rw [t] at x;norm_num at x))
  have m₀ : (p s,v s)∈m.shell (m.energy (p s) (v s)) 0 := ⟨Trace.valid c _ (holds j),rfl,l⟩
  have u : ¬lengths (hull m (p s,v s)) := by
    rintro ⟨f,n,z⟩
    exact d ⟨f,n,fun _ k => z _ (contains_arc c j k)⟩
  obtain ⟨hk,hd⟩ := same_equations c j
  have a := (zero_seed m₀).mpr (by rwa [←hk])
  obtain ⟨x,y,_⟩ := narrow (Trace.level m₀) (cart_prime m₀) (persistent m _) u a
  rw [←hd,←hk] at x
  rw [←hd] at y
  have r := (rates_iff w).mp x
  refine Or.inr ⟨?_,r,rates_finite g w r⟩
  by_cases h : (positionEquations (Trace.arc I p v)).height=2
  · exact Or.inl ⟨by rw [x,h];norm_num,h⟩
  have z := (ENat.add_one_le_iff (by simp : (2:ℕ∞)≠⊤)).mpr (lt_of_le_of_ne e (Ne.symm h))
  have k : (positionEquations (Trace.arc I p v)).height=3 := le_antisymm y z
  exact Or.inr ⟨by rw [x,k];norm_num,k⟩

set_option maxHeartbeats 700000 in
theorem eight_three (c : m.CartesianMotion I p v) (j : s∈I)
    (l : m.angular (p s) (v s)=0)
    (k : (cartEquations (Trace.arc I p v)).height=8)
    (d : (positionEquations (Trace.arc I p v)).height=3) :
    ∃ f : SidePoly, f≠0 ∧ ∀ t∈I, MvPolynomial.eval (dist (p t).pair) f=0 := by
  have h : lengths (Trace.arc I p v) := by
    by_contra n
    have z := counts_free c j l n
    dsimp only at z
    rcases z with ⟨z,_⟩|⟨⟨_,b⟩|⟨b,_⟩,_⟩
    · exact (by norm_num : (8:ℕ∞)≠6) (k.symm.trans z)
    · exact (by norm_num : (3:ℕ∞)≠2) (d.symm.trans b)
    exact (by norm_num : (8:ℕ∞)≠9) (k.symm.trans b)
  obtain ⟨f,y,e⟩ := h
  exact ⟨f,y,fun t a => e (p t,v t) (Trace.holds (p:=p) (v:=v) a)⟩

#print axioms counts_free
#print axioms eight_three
end
end Three.RealPhase.Data.Shape
