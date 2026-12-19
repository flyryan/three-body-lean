module

public import Ridge.Chart

@[expose] public section
noncomputable section
namespace Ridge
open Set Filter Topology Polynomial

open Finset
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {X Y Z K : ι → ℝ} {s r : ℝ} {a b c d i j u v : ι}


theorem choose (f : Chart X Y Z) : ∃ r s, Peak X Y Z r s := by
  let L₁ := fun p : ι×ι => |Z p.1-Z p.2|/|Y p.1-Y p.2|
  let L₂ := fun p : ι×ι => (X p.1-X p.2)/(Z p.1-Z p.2)
  let T := univ.filter (fun p : ι×ι => Y p.1 ≠ Y p.2 ∧ Z p.1 ≠ Z p.2)
  have h (i j) : (i,j)∈T ↔ Y i ≠ Y j ∧ Z i ≠ Z j := by simp [T]
  obtain ⟨i,j,a,b⟩ := f.uneven
  obtain ⟨p,pT,e⟩ := T.exists_max_image L₁ ⟨(i,j),(h i j).mpr ⟨a,b⟩⟩
  obtain ⟨⟨i₀,j₀⟩,q,w⟩ := (T.filter fun q => L₁ q=L₁ p).exists_max_image L₂
    ⟨p,mem_filter.mpr ⟨pT,rfl⟩⟩
  obtain ⟨l,d⟩ := mem_filter.mp q
  obtain ⟨g,k⟩ := (h _ _).mp l
  let r := L₂ (i₀,j₀)
  have s : 0<L₁ p := by
    rw [←d]
    exact div_pos (abs_pos.mpr (sub_ne_zero.mpr k)) (abs_pos.mpr (sub_ne_zero.mpr g))
  refine ⟨r,L₁ p,s,⟨i₀,j₀,d ▸ hit g k⟩,?_,?_⟩
  · intro i j n
    by_cases t : Z i=Z j
    · rw [t,sub_self]
      exact mul_nonneg s.le (abs_nonneg _)
    exact (le_abs_self _).trans ((div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr n.symm))).mp
      (e (j,i) ((h j i).mpr ⟨n.symm,Ne.symm t⟩)))
  intro i j n y
  have z : 0<Z j-Z i := y.symm ▸ mul_pos s (abs_pos.mpr (sub_ne_zero.mpr n.symm))
  have t : L₁ (j,i)=L₁ p := by
    apply (div_eq_iff (abs_pos.mpr (sub_ne_zero.mpr n.symm)).ne').mpr
    exact (abs_of_pos z).trans y
  have u := (div_le_iff₀ z).mp (w (j,i) (mem_filter.mpr
    ⟨(h j i).mpr ⟨n.symm,sub_ne_zero.mp z.ne'⟩,t⟩))
  change X j-X i ≤ r*(Z j-Z i) at u
  linarith

end Ridge
