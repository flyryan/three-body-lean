import PatchFinal

/-! A finite closed list of successive derivatives. The differentiation law is needed only along paths. -/
namespace Three.JetPath
noncomputable section
open Set Filter Topology
variable {A : Type} [CommRing A] {D : A → A} {f : A} {n : ℕ} {I : Set ℝ} {s t : ℝ} {z : ℝ → A →+* ℝ}

def tower (D : A → A) (f : A) : ℕ →o Ideal A where
  toFun k := Ideal.span (Set.range (fun i : Fin k => D^[i.val] f))
  monotone' := by
    intro i j h
    apply Ideal.span_mono
    rintro _ ⟨a,rfl⟩
    exact ⟨⟨a.val,lt_of_lt_of_le a.isLt h⟩,rfl⟩

theorem close [IsNoetherianRing A] (D : A → A) (f : A) :
    ∃ (n : ℕ) (b : Fin (n+1) → Fin (n+1) → A), ∀ i : Fin (n+1),
      D (D^[i.val] f)=∑ j, b i j * D^[j.val] f := by
  obtain ⟨n,e⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian A A) (tower D f)
  have h (i : Fin (n+1)) : D (D^[i.val] f)∈tower D f (n+1) := by
    rw [←e _ (by omega),e (n+2) (by omega),← Function.iterate_succ_apply' D i.val f]
    apply Ideal.subset_span
    exact ⟨⟨i.val+1, by omega⟩, rfl⟩
  choose b g using fun i => Ideal.mem_span_range_iff_exists_fun.mp (h i)
  exact ⟨n,b,fun i => (g i).symm⟩

end
end Three.JetPath
