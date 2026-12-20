import GramMixed

/-! For a single ordinary motion, the angular vector determines
which of two thresholds detects an extra equation in intrinsic data. -/
namespace Three.RealPhase.Data.Shape
noncomputable section
open Trace Restriction
variable {m : Data} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {h : ℝ} {ℓ : V ℝ}
  {r : Snapshot}

lemma arc (c : m.CartesianMotion I p v) (j : s∈I) (a : (p s,v s)∈m.shell h ℓ) :
    extra m h ℓ (Trace.arc I p v) ↔ extra m h ℓ (hull m (p s,v s)) := by
  rw [criterion ((contains_arc c j).trans (Trace.level a)),criterion (Trace.level a),
    exact_ideal c j,Trace.equations a.1]

lemma zero_seed (a : r∈m.shell h 0) :
    extra m h 0 (hull m r) ↔ 8 ≤ (cartEquations (hull m r)).height := by
  rw [zero (Trace.level a) (cart_prime a) (persistent m _)]
  refine ⟨fun k => ?_,fun w => Family.above ((by norm_num : (7:ℕ∞)≤8).trans w)⟩
  exact (hull_zero a).resolve_left (fun e => k.2 e (one_relation (in_plane a)))

theorem ordinary (c : m.CartesianMotion I p v) (j : s∈I) :
    let h := m.energy (p s) (v s)
    let ℓ := m.angular (p s) (v s)
    let k := (cartEquations (Trace.arc I p v)).height
    extra m h ℓ (Trace.arc I p v) ↔
      (ℓ=0 ∧ 8≤k) ∨ (ℓ≠0 ∧ 6≤k) := by
  intro h ℓ k
  have a : (p s,v s)∈m.shell h ℓ := ⟨Trace.valid c _ (holds j),rfl,rfl⟩
  unfold k
  rw [arc c j a,(same_equations c j).1]
  by_cases w : ℓ=0
  · rw [w] at a ⊢
    simp only [zero_seed a,ne_eq,not_true_eq_false,false_and,true_and,or_false]
  simp only [nonzero (Trace.level a) w (cart_prime a) (persistent m _),w,ne_eq,not_false_eq_true,
    false_and,true_and,false_or]

theorem measurable (c : m.CartesianMotion I p v) (j : s∈I) :
    let h := m.energy (p s) (v s)
    let ℓ := m.angular (p s) (v s)
    let k := (cartEquations (Trace.arc I p v)).height
    (∃ F : Poly, (∀ t∈I, MvPolynomial.eval (gram (p t,v t)) F=0) ∧
      ∃ r∈m.shell h ℓ, MvPolynomial.eval (gram r) F≠0) ↔
        (ℓ=0 ∧ 8≤k) ∨ (ℓ≠0 ∧ 6≤k) := by
  intro h ℓ k
  apply Iff.trans _ (ordinary c j)
  constructor
  · rintro ⟨F,u,w⟩
    exact ⟨F,by rintro _ ⟨t,b,rfl⟩;exact u t b,w⟩
  rintro ⟨F,u,w⟩
  exact ⟨F,fun t b => u _ (holds b),w⟩

#print axioms measurable
end
end Three.RealPhase.Data.Shape
