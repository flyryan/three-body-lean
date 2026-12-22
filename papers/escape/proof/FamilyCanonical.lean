import FamilyCriterion

/-! At the first two relevant source heights the enlargement is
unique. It is the smallest algebraic family through the given one
whose equations are stable under every infinitesimal rotation. -/
namespace Three.RealPhase.Data.Family
noncomputable section
open Symmetry Restriction
variable {m : Data} {S T U : Set Snapshot} {h : ℝ} {e : ℕ∞}

def greatest (m : Data) (S T : Set Snapshot) :=
  ∀ I : Ideal Phase, I≤equationsOf S →
    (∀ ω D, m.Spin ω D → Maintains D I) → I≤equationsOf T

lemma greatest.unique (a : greatest m S T) (ne : e≠⊤) (E : Enlargement m h S T e)
    (b : Enlargement m h S U e) (z : rotations m U) : T=U := by
  let := phase_noetherian
  have p := (same_prime E.family.level).mp E.family.prime
  have q := (same_prime b.family.level).mp b.family.prime
  have k := a _ (antitone b.contains) z
  have d : equationsOf U=equationsOf T := by
    by_contra w
    have r := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne k w)
    have v := (ENat.add_one_le_iff (Ideal.height_ne_top q.ne_top)).mp r
    have l : (equationsOf U).height+e=(equationsOf T).height+e := by
      rw [←cartesian_count (m:=m) (S:=U) (fun _ j => (b.family.level j).1),
        ←cartesian_count (m:=m) (S:=T) (fun _ j => (E.family.level j).1),←b.loss,←E.loss]
    exact v.not_ge ((ENat.add_le_add_iff_right ne).mp l.ge)
  rw [←equal E.family.level E.algebraic,←equal b.family.level b.algebraic]
  ext r
  simp only [locus,Set.mem_ofPred_eq,d]

lemma Enlargement.at_six (E : Enlargement m h S T e) (w : e≠⊤)
    (k : (cartEquations S).height=6+e) : (cartEquations T).height=6 := by
  have a := E.loss.symm.trans k
  exact le_antisymm ((ENat.add_le_add_iff_right w).mp a.le)
    ((ENat.add_le_add_iff_right w).mp a.ge)

lemma greatest.six (a : greatest m S T) (E : Enlargement m h S T e) (w : e≠⊤)
    (k : (cartEquations S).height=6+e) (b : Enlargement m h S U e) : T=U :=
  a.unique w E b (low_rotation b.family b.free (b.at_six w k))

end
end Three.RealPhase.Data.Family
