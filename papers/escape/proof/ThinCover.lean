import ThinFamilies

/-! Every exceptional ordinary launch is contained in one member of the countable list. -/
namespace Three.Thin
noncomputable section
open Symmetry RealPhase RealPhase.Data _root_.Three.SixField
variable {m : Data} {h η : ℝ} {ℓ : V ℝ} {δ : ℝ → ℝ} {D : Phase → Phase}
  {P J : Ideal Phase} {S : Set Snapshot}
  {Q : Ideal Phase} {n : ℕ} {r : Snapshot}


lemma covers (l : ℓ≠0) (k : r∈m.shell h ℓ)
    (b : 6≤(cartEquations (Trace.hull m r)).height) :
    ∃ S∈catalogue m h ℓ, r∈S := by
  have t := Trace.level k
  have a : ∀ x∈Trace.hull m r, m.Valid x := fun _ u => (t u).1
  rw [cartesian_count a,Trace.equations k.1] at b
  have j : m.joint h ℓ ≤ Trace.ideal m r :=
    Symmetry.maximal m.law (point_on k) (m.joint_stable h ℓ)
  have x : exceptional m h ℓ (Trace.ideal m r) :=
    ⟨Trace.prime m r,b,j,core_stable m.law _,.inl l⟩
  obtain ⟨P,u,p,v⟩ := Thin.lower x
  have e : r∈family m P := ⟨k.1,u.trans (core_le _ _)⟩
  exact ⟨family m P,⟨P,⟨p,v,⟨r,e⟩⟩,rfl⟩,e⟩

lemma eliminates
    (a : ∃ S∈catalogue m h ℓ, r∈S) :
    6≤(cartEquations (Trace.hull m r)).height := by
  obtain ⟨S,e,b⟩ := a
  obtain ⟨_,s,d,c,v⟩ := properties e
  have j := Trace.smallest s.1 c d b
  exact v.trans (Ideal.height_mono (fun _ z _ u => z _ (j u)))

theorem characterize (l : ℓ≠0) (k : r∈m.shell h ℓ) :
    Trace.hull m r≠m.shell h ℓ ↔ ∃ S∈catalogue m h ℓ, r∈S := by
  constructor
  · intro u
    rcases Trace.hull_nonzero k l with ⟨e,_⟩|t
    · exact (u e).elim
    exact covers l k t
  intro a e
  have g := eliminates a
  rw [e,(m.shell_real h ℓ).2.2.2.2] at g
  norm_num at g

end
end Three.Thin
