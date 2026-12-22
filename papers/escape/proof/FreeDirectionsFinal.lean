import FreeDirectionsProper

/-! Outside countably many proper algebraic sets no exceptional family with free plane directions can pass through a launch. -/
namespace Three.FreeDirections
noncomputable section
open Symmetry RealPhase RealPhase.Data RealPhase.Data.Restriction _root_.Three.SixField
variable {m : Data} {h : ℝ} {P J Q : Ideal Phase} {T S : Set Snapshot} {r : Snapshot} {n : ℕ}


open LevelChart

theorem typical_avoid (m : Data) (h : ℝ) :
    widespread m h 0 (fun r => ¬ ∃ S ∈ catalogue m h, r ∈ S) := by
  let _ : Countable (list m h) := (count m h).to_subtype
  choose b j v using fun i : list m h => witness i.property
  apply typical.mono (avoid v)
  rintro _ g r u ⟨_,⟨P,a,rfl⟩,w⟩
  exact g r u ⟨P,a⟩ (RingHom.mem_ker.mp (w.2 (j ⟨P,a⟩)))

theorem outside {r : Snapshot} (a : ¬ ∃ S ∈ catalogue m h, r ∈ S)
    (f : Free m h T) (p : (cartEquations T).IsPrime) (u : m.Persists T) (k : r ∈ T) :
    (cartEquations T).height < 6 := by
  refine lt_of_not_ge fun b => ?_
  obtain ⟨S,z,g⟩ := covers f p u b
  exact a ⟨S,z,g k⟩

theorem full {r : Snapshot} (a : ¬ ∃ S ∈ catalogue m h, r ∈ S)
    (f : Free m h T) (p : (cartEquations T).IsPrime) (u : m.Persists T)
    (c : m.algebraicOnEnergy h T) (k : r ∈ T) : T = m.shell h 0 := by
  rcases f.level.eq_or_ssubset with e | e
  · exact e
  have d := outside a f p u k
  have z := extra_five e.1 (extra_of_closed e c)
  have q : (cartEquations T).height = 5 :=
    le_antisymm ((ENat.lt_add_one_iff (by simp)).mp (by norm_num;exact d)) z
  exact (f.free (fifth_necessary f.level p q u).2.2).elim

end
end Three.FreeDirections
