import BranchDouble

/-! After the roots are adjoined the same denominator suffices for the entire field. -/
namespace Three.Branch
noncomputable section
open ZPlane ZPlane.Body SquareClasses LogPole
variable {E : Type*} [Field E] {S T B : Subring E} {u v t x y z : E}
    {J : Type*} {r : J → E} {I : Finset J} {i j : J}


variable [CharZero E] {ρ : Fin 3 → E} {σ : Fin 3 → E →+* E}
    {b : Fin 3} (f : Roots S ρ σ) (h : generated B ρ)
    (g : FieldInside B) (s : Indep B ρ)
include f h g s

theorem regular_cover (a : Parameter S u) (k : ∀ x∈B, LogPole.Clears S u x)
    (w : ∀ i, (ρ i*ρ i)⁻¹∈S) :
    Parameter (join S ρ Finset.univ) u ∧ ∀ x, LogPole.Clears (join S ρ Finset.univ) u x := by
  have p := unbranched f (I:=Finset.univ) a (fun i _ => w i)
  exact ⟨p,p.cover h g s (fun x l => over (m:=1) ⟨1,Subring.one_mem _,
    by rw [pow_one,mul_one]⟩ (base _ _) (k x l)) (fun i => member _ _ (Finset.mem_univ i))⟩

theorem branch_cover (a : Parameter S (ρ b*ρ b))
    (k : ∀ x∈B, LogPole.Clears S (ρ b*ρ b) x)
    (w : ∀ i, i≠b → (ρ i*ρ i)⁻¹∈S) :
    Parameter (join S ρ Finset.univ) (ρ b) ∧
    ∀ x, LogPole.Clears (join S ρ Finset.univ) (ρ b) x := by
  have p := branched f (Finset.mem_univ b) a (fun i _ l => w i l)
  exact ⟨p,p.cover h g s (fun x l => over_root (base _ _) rfl (k x l))
    (fun i => member _ _ (Finset.mem_univ i))⟩

end
end Three.Branch
