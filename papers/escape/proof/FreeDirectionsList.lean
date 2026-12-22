import FreeDirectionsCore

/-! A single countable family covers even the high codimension cases. -/
namespace Three.FreeDirections
noncomputable section
open Symmetry RealPhase RealPhase.Data RealPhase.Data.Restriction _root_.Three.SixField
variable {m : Data} {h : ℝ} {P J Q : Ideal Phase} {T S : Set Snapshot} {r : Snapshot} {n : ℕ}


def list (m : Data) (h : ℝ) :=
  {P : Ideal Phase | P = descended m h 0 P ∧ ∃ T, Free m h T ∧ Reached m h T P}

def catalogue (m : Data) (h : ℝ) := Thin.family m '' list m h

lemma count (m : Data) (h : ℝ) : (list m h).Countable :=
  (SixField.count m h 0).mono fun _ y => y.1

theorem countable (m : Data) (h : ℝ) : (catalogue m h).Countable :=
  (count m h).image _

lemma inside (f : Free m h T) (k : Reached m h T P) : T ⊆ Thin.family m P :=
  fun s a => ⟨(f.level a).1,fun _ g => RingHom.mem_ker.mpr (k.below g _ ⟨s,a,rfl⟩)⟩

lemma larger (f : Free m h T) (a : T ⊆ S) (v : S ⊆ m.shell h 0) : Free m h S := by
  obtain ⟨r,j,w⟩ := f.triangle
  refine ⟨v,⟨r,a j,w⟩,?_⟩
  rintro ⟨F,b,c⟩
  exact f.free ⟨F,b,fun r j => c r (a j)⟩

lemma covers_prime (f : Free m h T) (k : Reached m h T P) :
    ∃ S ∈ catalogue m h, T ⊆ S := by
  obtain ⟨Q,_,j,y⟩ := lower f k
  exact ⟨Thin.family m Q,⟨Q,⟨y,T,f,j⟩,rfl⟩,inside f j⟩

theorem covers (f : Free m h T) (p : (cartEquations T).IsPrime) (u : m.Persists T)
    (b : 6 ≤ (cartEquations T).height) : ∃ S ∈ catalogue m h, T ⊆ S := by
  have a : ∀ r ∈ T, m.Valid r := fun _ t => (f.level t).1
  rw [cartesian_count a] at b
  exact covers_prime (P:=equationsOf T) f
    ⟨(same_prime f.level).mp p,b,level_below f.level,invariant_set a u,le_rfl⟩

end
end Three.FreeDirections
