import FamilySix

/-! A precise reduction to the six-equation problem at zero angular
momentum. Uniqueness concerns the larger physical family itself. -/
namespace Three.RealPhase.Data.Family
noncomputable section
open Restriction Symmetry
variable {m : Data} {S T : Set Snapshot} {h : ℝ}
  (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
  (c : m.algebraicOnEnergy h S) (n : ∃ r∈S, area r≠0)
include s p n

theorem seven (b : planeRelation S) (k : (cartEquations S).height=7) (u : m.Persists S) :
    ∃! T, parent m h S T := by
  have q : ¬onePlane S := fun v => fixed_no_seven s p u v k
  obtain ⟨r,j,w⟩ := n
  obtain ⟨T,E,_,ω,D,a,x⟩ := one_step ⟨s,p,⟨r,j,w⟩,u⟩ b q j w
  have g : greatest m S T := by
    intro I l z
    rw [x]
    exact maximal a.change.law l (z ω D a)
  exact parent.unique E g (by simp) (by rw [k];norm_num)

theorem eight (b : onePlane S) (k : (cartEquations S).height=8) (u : m.Persists S) :
    ∃! T, parent m h S T := by
  obtain ⟨r,j,w⟩ := n
  obtain ⟨T,E,_,ω,D,a,v,Z,d,x⟩ := two_steps ⟨s,p,⟨r,j,w⟩,u⟩ b j w
  have g : greatest m S T := by
    intro I l z
    rw [x]
    exact maximal d.change.law (maximal a.change.law l (z ω D a)) (z v Z d)
  exact parent.unique E g (by simp) (by rw [k];norm_num)

include c

theorem seven_iff (b : planeRelation S) (k : (cartEquations S).height=7) :
    m.Persists S ↔ ∃! T, parent m h S T := by
  refine ⟨seven s p n b k,?_⟩
  rintro ⟨T,y,_⟩
  obtain ⟨F,x,z⟩ := b
  have E : Enlargement m h S T 1 := y.enlarge (by rw [k];norm_num)
  exact inherits (T:=restrict m h T F) (h:=h) (ℓ:=0) (fun _ j => j.2.1)
    (restrict_motion m h E.family.motion F) (recover_variable s p c n E ⟨x,z⟩)

theorem eight_iff (b : onePlane S) (k : (cartEquations S).height=8) :
    m.Persists S ↔ ∃! T, parent m h S T := by
  refine ⟨eight s p n b k,?_⟩
  rintro ⟨T,y,_⟩
  obtain ⟨r,j,w⟩ := n
  exact (fixed_iff s p c b j w).mpr ⟨T,y.enlarge (by rw [k];norm_num),y.axis _⟩

end
end Three.RealPhase.Data.Family
