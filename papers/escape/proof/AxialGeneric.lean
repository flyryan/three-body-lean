import AxialEnergy

/-! At the generic point, nonzero area implies both axes are nonzero. The
freedom to vary velocity precludes zero kinetic energy. -/
namespace Three.Axial
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {t : Edge} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E}

lemma axes_nz (s : S ⊆ m.shell h 0) (k : RingHom.ker φ=equationsOf S)
    (n : ∃ r∈S, area r≠0) (t : Edge) (j) : φ ∘ axis t j position≠0 := by
  obtain ⟨r,i,n⟩ := n
  intro q
  apply both n t j
  rw [←read_q (s i).1,←hom]
  funext w
  have a : axis t j position w∈equationsOf S := by
    rw [←k,RingHom.mem_ker]
    exact congrFun q w
  exact a _ (Set.mem_image_of_mem relative i)

lemma zero_kinetic {v : Triple} (q : m.kinetic v=0) : v.pair=0 := by
  have a := mul_nonneg m.h₁.le (RealPhase.sq_nonneg v.a)
  have b := mul_nonneg m.h₂.le (RealPhase.sq_nonneg v.b)
  have c := mul_nonneg m.h₃.le (RealPhase.sq_nonneg v.c)
  have d (r : ℝ) (h : 0<r) (x : V ℝ) (k : r*(x ⋆₃ x)≤0) : x=0 := by
    by_contra n
    exact (mul_pos h (norm_positive n)).not_ge k
  rw [Data.kinetic] at q
  have f := (mul_eq_zero.mp q).resolve_left (inv_ne_zero two_ne_zero)
  rw [Triple.pair,d _ m.h₁ v.a (by linarith),d _ m.h₂ v.b (by linarith),
    d _ m.h₃ v.c (by linarith),sub_zero]
  funext i;cases i <;> rfl

lemma kinetic_nz (s : S ⊆ m.shell h 0) (k : RingHom.ker φ=equationsOf S)
    {Z : E → E} (z : Law Z) (w : ¬∀ i, Z (φ (velocity i))=0) : φ m.T≠0 := by
  intro a
  have u : m.T∈equationsOf S := by rw [←k];exact a
  apply w
  intro i
  have v : velocity i∈equationsOf S := by
    rintro _ ⟨r,b,rfl⟩
    have c := u _ (Set.mem_image_of_mem relative b)
    rw [read_T (s b).1] at c
    exact congrFun ((read_v (s b).1).trans (zero_kinetic c)) i
  rw [←k,RingHom.mem_ker] at v
  rw [v,z.zero]

end
end Three.Axial
