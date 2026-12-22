import BoundaryFocusCompare

/-! The selected readings approach any quantitatively exposed point, attained or not. -/
namespace Three.BoundaryFocus
noncomputable section
open MvPolynomial Filter Topology Set SampleCritical SampleSwap SamplePoint BoundaryLift
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]


def values (φ : R →+* ℝ) (f z : MvPolynomial ι R) : Set ℝ :=
  {t | ∃ x,eval₂Hom φ x f=0 ∧ eval₂Hom φ x z=t}

def controls (S : Set ℝ) (y c : ℝ) : Prop :=
  ∀ w∈S,(y-c)^2+(w-y)^2/2 ≤ (w-c)^2

variable {φ : R →+* ℝ} {f z : MvPolynomial ι R} {c y : ℝ} {d : ℕ}

omit [Fintype ι] in
lemma approx (h : y∈closure (values φ f z)) {a : ℝ} (q : (y-c)^2<a) :
    ∃ v,eval₂Hom φ v f=0 ∧ (eval₂Hom φ v z-c)^2<a := by
  have e : {t : ℝ | (t-c)^2<a}∈𝓝 y :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds q
  obtain ⟨t,q₁,k,u,rfl⟩ := mem_closure_iff_nhds.mp h _ e
  exact ⟨k,u,q₁⟩

lemma focus (hd : 0<d) (h : y∈closure (values φ f z))
    (g : controls (values φ f z) y c) {t : ℝ→ℝ}
    (e : ∀ L,t L∈values φ f z)
    (k : ∀ L u,eval₂Hom φ u f=0 →
          bias d L c (t L) ≤ weight d u+bias d L c (eval₂Hom φ u z)) :
    Tendsto t atTop (𝓝 y) := by
  refine Metric.tendsto_nhds.mpr fun ε a=>?_
  obtain ⟨v,r,p⟩ := approx h (c:=c)
    (lt_add_of_pos_right ((y-c)^2) (show 0<ε^2/2 by positivity))
  filter_upwards [below hd p (fun L=>k L v r)] with L l
  rw [Real.dist_eq]
  by_contra! w
  have b := pow_le_pow_left₀ a.le w 2
  rw [sq_abs] at b
  linarith [g _ (e L)]

end
end Three.BoundaryFocus
