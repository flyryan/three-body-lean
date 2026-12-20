import FastPivotEliminate

/-! One polynomial per finite list detects all its linear relations. -/
namespace Three.FastPivot
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid FastHead MvPolynomial
variable {m : Data} {n : ℕ} {c : Fin n → ℝ} {S : Set Snapshot} {I : Set ℝ}
variable {t s : ℝ} {p v : ℝ → Triple} {F G P Q : Code n}

variable {ι : Type} {A : Finset ι} {f g : ι → Code n} {a : ι → ℝ} {x : ℝ → Block n}

theorem point (H : Region m S) : ∃ z, z ∈ S := by
  by_contra! p
  apply H.prime.one_notMem
  rintro _ ⟨z,i,rfl⟩
  exact (p z i).elim

def Decides (m : Data) (S : Set Snapshot) (c : Fin n → ℝ)
    (A : Finset ι) (f : ι → Code n) (F : Code n) :=
  ∀ ⦃I : Set ℝ⦄ ⦃x : ℝ → Block n⦄, Runs m S c I x → IsOpen I →
    ∀ t ∈ I, value (x t) F ≠ 0 →
    ∀ a, (∀ t ∈ I, value (x t) (combo A f a) = 0) → Vanishes S (combo A f a)

theorem pivot (H : Region m S) (y : FastHead.Rigid m S c)
    (A : Finset ι) (f : ι → Code n) :
    ∃ F : Code n, ¬Vanishes S F ∧ Decides m S c A f F := by
  classical
  induction A using Finset.strongInductionOn generalizing f with
  | _ A ih =>
    by_cases u : ∀ i ∈ A, Vanishes S (f i)
    · obtain ⟨z,v⟩ := point H
      refine ⟨1,fun k => (by have y := k (fun _ => z) (fun _ => v); rw [map_one] at y; exact one_ne_zero y),?_⟩
      intro I x _ _ t _ _ a _ r p
      rw [read]
      exact Finset.sum_eq_zero fun i j => by rw [u i j r p,mul_zero]
    push Not at u
    obtain ⟨i,j,w⟩ := u
    obtain ⟨B,v,k⟩ := ih _ (Finset.erase_ssubset j) (fun t => cut m c (f i) (f t))
    refine ⟨f i * B,fun a => (region_product H a).elim w v,?_⟩
    intro I x b o t p e a z
    rw [map_mul,mul_ne_zero_iff] at e
    have l := k b o t p e.2 a (eliminate j b o z)
    exact restore j w y l (b.stays t p) e.1 (z t p)

end
end Three.FastPivot
