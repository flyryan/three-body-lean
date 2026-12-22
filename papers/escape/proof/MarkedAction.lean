import MarkedSigns
import NullBarrier

/-! Construct each distance reversal from the simple zeros.
It commutes with the derivative by uniqueness at every square root. -/
namespace Three.ZPlane
noncomputable section
open SquareClasses
variable {R E : Type*} [CommRing R] [Field E] [CharZero E]
  {ι : R →+* E} {D : E → E} {t : E} {ρ : Fin 3 → E}

lemma generated.invol (d : Law D) (h : generated (track d).ratios ρ)
    (s : Indep (track d).ratios ρ) (σ : E →+* E)
    (fix : ∀ x∈(track d).ratios, σ x=x) {i : Fin 3}
    (rev : ∀ j, σ (ρ j)=if i=j then -ρ j else ρ j) :
    ∀ x, σ (σ x)=x := by
  have a (x) (k : x∈(track d).ratios) : (σ.comp σ) x=x := by
    rw [RingHom.comp_apply,fix _ k,fix _ k]
  have b (j) : (σ.comp σ) (ρ j)=ρ j := by
    rw [RingHom.comp_apply,rev]
    split
    · rw [map_neg,rev,ite_eq_left (by assumption),neg_neg]
    · rw [rev,ite_eq_right (by assumption)]
  exact fun x => fix_root (fix_root (fix_root a (b 0)) (b 1)) (b 2)
    x (h.span (field_ratios _) s x)

lemma generated.move (d : Law D) (h : generated (track d).ratios ρ)
    (s : Indep (track d).ratios ρ) (σ : E →+* E)
    (fix : ∀ x∈(track d).ratios, σ x=x) :
    ∀ x, σ (D x)=D (σ x) := by
  have up : Rule σ (σ ∘ D) := d.post σ
  have dn : Rule σ (D ∘ σ) := d.pre σ
  let w := up.minus dn
  have a : (track d).ratios ≤ w.ker := by
    intro x k
    change σ (D x)-D (σ x)=0
    rw [fix _ k,fix _ (rat_der d k),sub_self]
  have r (j) : ρ j∈w.ker := by
    by_cases b : ρ j=0
    · rw [b];exact w.ker.zero_mem
    apply w.root _ (mul_ne_zero b b)
    apply a
    fin_cases j
    · exact s.ma
    · exact s.mb
    · exact s.mc
  exact fun x => sub_eq_zero.mp (h _ a r w.field x)

theorem action_exists (d : Law D) (h : generated (track d).ratios ρ)
    (cuts : Cuts d (fun i => ρ i*ρ i))
    (dt : D t=0) (rt : t∈ι.range) (closed : ∀ x∈ι.range, D x∈ι.range)
    (kept : ∀ σ : E →+* E, (∀ x∈(track d).ratios, σ x=x) →
      (∀ j, σ (ρ j)=ρ j ∨ σ (ρ j)= -ρ j) → ∀ x∈ι.range, σ x∈ι.range) :
    Nonempty (Action ι D t ρ) := by
  have s : Indep (track d).ratios ρ := cuts.seven
  have f := field_ratios (track d)
  choose σ fix neg using h.sign f s
  refine ⟨⟨d,dt,rt,closed,σ,fix,fun i => h.invol d s _ (fix i) (neg i),
    neg,fun i => h.move d s _ (fix i),?_,?_⟩⟩
  · intro i
    apply kept _ (fix i)
    intro j
    rw [neg];split <;> simp
  intro x k
  have z := h.span f s x
  unfold tower at z
  have t2 := drop_root z (fix_root (fix_root (fix 2)
    (show σ 2 (ρ 0)=ρ 0 by rw [neg]; norm_num))
    (show σ 2 (ρ 1)=ρ 1 by rw [neg]; norm_num))
    (by rw [neg];simp) (k 2)
  have t1 := drop_root t2 (fix_root (fix 1)
    (show σ 1 (ρ 0)=ρ 0 by rw [neg];norm_num))
    (by rw [neg];simp) (k 1)
  exact drop_root t1 (fix 0) (by rw [neg];simp) (k 0)

end
end Three.ZPlane
