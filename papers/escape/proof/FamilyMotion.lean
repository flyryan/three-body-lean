import FamilyDirectionData

/-! One or two rotations restore unrestricted normal directions.
The drop in position height accounts for the entire drop in height.
Thus the generic velocity dimension over the positions is unchanged. -/
namespace Three.RealPhase.Data.Family
noncomputable section
open Symmetry Restriction
variable {m : Data} {S T : Set Snapshot} {h : ℝ} {r : Snapshot} {e : ℕ∞}

structure Matched (m : Data) (h : ℝ) (S T : Set Snapshot) (e : ℕ∞) : Prop
    extends Enlargement m h S T e where
  positions : (positionEquations S).height=(positionEquations T).height+e
  universal : greatest m S T

theorem varying (g : Preserved m h S) (b : planeRelation S) (q : ¬onePlane S)
    (k : r∈S) (n : area r≠0) :
    ∃ T, Matched m h S T 1 ∧ axial m T (area r) := by
  obtain ⟨T,E,y,ω,D,a,x⟩ := one_step g b q k n
  refine ⟨T,⟨E,?_,?_⟩,y⟩
  · exact Pos.height a g.level g.prime E.family.level x
      (fun l => E.free (Pos.transfer l.ge b))
  intro I u z
  rw [x]
  exact maximal a.change.law u (z ω D a)

theorem fixed (g : Preserved m h S) (b : onePlane S) (k : r∈S) (n : area r≠0) :
    ∃ T, Matched m h S T 2 ∧ axial m T (area r) := by
  obtain ⟨U,i,l,v,q,e,ω,D,a,x⟩ := first_step g b k n
  obtain ⟨T,E,y⟩ := varying l v q (i k) n
  have t := Pos.height a g.level g.prime l.level x (fun h =>
    q (Pos.same_fixed h.ge b l k i n))
  refine ⟨T,⟨⟨i.trans E.contains,E.family,E.algebraic,E.free,?_⟩,?_,?_⟩,y⟩
  · rw [e,E.loss,add_assoc,show (1:ℕ∞)+1=2 by norm_num]
  · rw [t,E.positions,add_assoc,show (1:ℕ∞)+1=2 by norm_num]
  intro I u z
  apply E.universal _ _ z
  rw [x]
  exact maximal a.change.law u (z ω D a)

lemma Matched.velocity (a : Matched m h S T e) (f : e≠⊤) (d : ℕ∞) :
    (cartEquations S).height=(positionEquations S).height+d ↔
      (cartEquations T).height=(positionEquations T).height+d := by
  rw [a.loss,a.positions,add_right_comm _ e d]
  exact ⟨fun g => le_antisymm ((ENat.add_le_add_iff_right f).mp g.le)
    ((ENat.add_le_add_iff_right f).mp g.ge),fun g => by rw [g]⟩

lemma Matched.rates (a : Matched m h S T e) (f : e≠⊤)
    (p : (cartEquations S).IsPrime) : algebraicRates S ↔ algebraicRates T := by
  rw [←rates_iff p,←rates_iff a.family.prime]
  exact a.velocity f _

end
end Three.RealPhase.Data.Family
