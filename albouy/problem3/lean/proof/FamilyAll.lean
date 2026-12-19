import FamilyOrder

/-! Three successive rotation cores already give the largest ideal
stable under every infinitesimal spatial rotation. -/
namespace Three.RealPhase.Data.Axes
noncomputable section
open Symmetry
variable {D : Fin 3 → Phase → Phase} {m : Data}
  {P : Ideal Phase} {f : Phase} (s : ∀ i, m.Spin (unit i) (D i))

def all (s : ∀ i, m.Spin (unit i) (D i)) (P : Ideal Phase) :=
  core (s 2).change.law (core (s 1).change.law (core (s 0).change.law P))

lemma powers : f∈all s P ↔ ∀ i j k, act D (ordered i j k) f∈P := by
  have e (i j k) : act D (ordered i j k) f=(D 0)^[i] ((D 1)^[j] ((D 2)^[k] f)) := by
    rw [ordered,join,join,power,power,power]
  simp_rw [e]
  exact ⟨fun h i j k => h k j i,fun h k j i => h i j k⟩

lemma all_words : f∈all s P ↔ ∀ w : Word, act D w f∈P := by
  rw [powers s]
  refine ⟨?_,fun h _ _ _ => h _⟩
  intro h w
  induction t : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    obtain ⟨i,j,k,e⟩ := arrange w
    have u := permute (f:=f) s (fun a r => ih a.length r a rfl) e []
      (by simpa using t.le)
    exact u.mpr (h i j k)

lemma component (i : Fin 3) (P : Ideal Phase) : Maintains (D i) (all s P) := by
  intro f k
  apply (all_words s).mpr
  intro w
  have b := (all_words s).mp k (w++[i])
  rw [join] at b
  exact b

theorem closed (P : Ideal Phase) {ω : V ℝ} {Z : Phase → Phase} (a : m.Spin ω Z) :
    Maintains Z (all s P) := by
  intro f k
  let Q := all s P
  rw [expansion s a,combine]
  exact Q.add_mem (Q.add_mem (Q.mul_mem_left _ (component s 0 P f k))
      (Q.mul_mem_left _ (component s 1 P f k))) (Q.mul_mem_left _ (component s 2 P f k))

theorem largest {I : Ideal Phase} (u : I≤P)
    (v : ∀ ω Z, m.Spin ω Z → Maintains Z I) : I≤all s P :=
  maximal _ (maximal _ (maximal _ u (v _ _ (s 0))) (v _ _ (s 1))) (v _ _ (s 2))

end
end Three.RealPhase.Data.Axes
