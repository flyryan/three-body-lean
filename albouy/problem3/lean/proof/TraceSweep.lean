import TraceHeight

/-! If an infinitesimal rotation acts nontrivially, adjoining the
rotated motions gives an invariant family of height exactly one less. -/
namespace Three.RealPhase.Data.Spin
noncomputable section
open Symmetry
variable {m : Data} {ω ℓ : V ℝ} {D : Phase → Phase} {h : ℝ} {S : Set Snapshot}
  (a : m.Spin ω D)
include a

theorem extend (s : S ⊆ m.shell h ℓ) (e : ω ×₃ ℓ=0) (u : m.Persists S)
    (p : (cartEquations S).IsPrime) (w : ¬Maintains D (equationsOf S)) :
    ∃ T, S ⊆ T ∧ T ⊆ m.shell h ℓ ∧ m.Persists T ∧
      (cartEquations T).IsPrime ∧ (cartEquations S).height=(cartEquations T).height+1 ∧
      equationsOf T=core a.change.law (equationsOf S) ∧ Maintains D (equationsOf T) := by
  have g : ∀ r∈S, m.Valid r := fun _ k => (s k).1
  have q := (same_prime s).mp p
  have k := a.sweep e (level_below s) w
  obtain ⟨_,z⟩ := a.change.bracket
  have v := preserve a.change.law (invariant_set g u) z
  obtain ⟨T,i,j,b,x⟩ := larger s a.change.law a.const k.level v
  have d : (cartEquations T).IsPrime :=
    (same_prime j).mpr (by rw [x];exact core_prime sc _ q)
  refine ⟨T,i,j,b,d,?_,x,by rw [x];exact core_stable _ _⟩
  rw [cartesian_count g,cartesian_count (m:=m) (fun _ r => (j r).1),x]
  exact k.height q w

lemma turns_dot {z : V Phase} (b : D ∘ z=(sc ∘ ω) ×₃ z) (n : V ℝ) :
    D (Frame.dot n z)=(sc ∘ n) ⋆₃ ((sc ∘ ω) ×₃ z) := by
  rw [Frame.dot,dif_dot a.change.law,show D ∘ (sc ∘ n)=0 from funext fun _ => a.const _,
    zero_dot,zero_add,b]

lemma read_turn {z : V Phase} {r : Snapshot} (v : m.Valid r)
    (b : D ∘ z=(sc ∘ ω) ×₃ z) (n : V ℝ) :
    observe (relative r) (D (Frame.dot n z))=n ⋆₃ (ω ×₃ (observe (relative r) ∘ z)) := by
  have f (y : V ℝ) : observe (relative r) ∘ (sc ∘ y)=y :=
    funext fun _ => read_scalar v _
  rw [a.turns_dot b,map_dot,map_cross,f,f]

end
end Three.RealPhase.Data.Spin
