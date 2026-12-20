import TriangleFormFinal

/-! Stable primes above a real locus with unrestricted plane directions. -/
namespace Three.FreeDirections
noncomputable section
open Symmetry RealPhase RealPhase.Data RealPhase.Data.Restriction _root_.Three.SixField
variable {m : Data} {h : ℝ} {P J Q : Ideal Phase} {T S : Set Snapshot} {r : Snapshot} {n : ℕ}


structure Free (m : Data) (h : ℝ) (T : Set Snapshot) : Prop where
  level : T ⊆ m.shell h 0
  triangle : ∃ r ∈ T, area r ≠ 0
  free : ¬planeRelation T

structure Reached (m : Data) (h : ℝ) (T : Set Snapshot) (P : Ideal Phase) : Prop where
  prime : P.IsPrime
  size : 6 ≤ P.height
  onLevel : m.joint h 0 ≤ P
  invariant : m.Invariant P
  below : P ≤ equationsOf T

lemma no_five (f : Free m h T) (j : Q.IsPrime) (b : m.joint h 0 ≤ Q)
    (i : m.Invariant Q) (l : Q ≤ equationsOf T) : Q.height ≠ 5 :=
  fun e => f.free (TriangleForm.restriction j e b i (fun _ a => (f.level a).1) l f.triangle)

lemma keep (f : Free m h T) (k : Reached m h T P) (j : Q.IsPrime)
    (b : m.joint h 0 ≤ Q) (i : m.Invariant Q) (l : Q ≤ P) (e : P.height = Q.height + 1) :
    Reached m h T Q := by
  have a : 5 ≤ Q.height := by
    apply (ENat.add_le_add_iff_right (show (1:ℕ∞) ≠ ⊤ by simp)).mp
    rw [←e]
    norm_num
    exact k.size
  have y := l.trans k.below
  have d : 5 < Q.height := lt_of_le_of_ne a (Ne.symm (no_five f j b i y))
  have z : 6 ≤ Q.height := by
    have := (ENat.add_one_le_iff (show (5:ℕ∞) ≠ ⊤ by simp)).mpr d
    norm_num at this
    exact this
  exact ⟨j,z,b,i,y⟩

end
end Three.FreeDirections
