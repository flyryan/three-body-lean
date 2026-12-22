import FamilyBarrier

/-! Converse for selected fixed planes. The larger family only
needs to admit one rotation about a nonzero axis in the plane. -/
namespace Three.RealPhase.Data.Family
noncomputable section
open Restriction
variable {m : Data} {S T : Set Snapshot} {h : ℝ} {r : Snapshot}
  (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
  (c : m.algebraicOnEnergy h S) (b : onePlane S) (k : r∈S) (w : area r≠0)
include s p c b k w

theorem recover_fixed (E : Enlargement m h S T 2) (a : axial m T (area r)) :
    component m S (flat T (area r)) := by
  have i : S ⊆ flat T (area r) := fun _ j => ⟨E.contains j,at_normal b k _ j⟩
  exact by_height s p c E (fun _ j => j.1) (antitone i) (fun _ => two_drop E a k w)

theorem fixed_iff :
    m.Persists S ↔ ∃ T, Enlargement m h S T 2 ∧ axial m T (area r) := by
  constructor
  · intro u
    obtain ⟨T,E,a,_⟩ := two_steps ⟨s,p,⟨r,k,w⟩,u⟩ b k w
    exact ⟨T,E,a⟩
  rintro ⟨T,E,a⟩
  have t := E.family.level
  exact inherits (T:=flat T (area r)) (h:=h) (ℓ:=0) (fun _ j => t j.1)
    (flat_motion t E.family.motion _) (recover_fixed s p c b k w E a)

end
end Three.RealPhase.Data.Family
