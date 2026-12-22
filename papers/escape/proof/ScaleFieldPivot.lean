import ScaleRayBridge

/-! A single polynomial exception works across all rays for each finite list. -/
namespace Three.ScaleField
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open MvPolynomial ScaleRay
variable {ι : Type} [Fintype ι] {R : Point → ℕ → ℝ → ι → ℝ}

/-- Polynomial dependence on the actual velocity, not only on its magnitude. -/
def Entries (R : Point → ℕ → ℝ → ι → ℝ) :=
  ∀ n i, ∃ f : Three.Poly ℝ, ∀ v x, 0 < x → R v n x i = eval (x • v) f

theorem regular (f : Three.Poly ℝ) (v : Point) :
    Regular (fun x : ℝ => eval (x • v) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact .const _
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p i h =>
    simp only [map_mul,eval_X,Pi.smul_apply,smul_eq_mul]
    exact h.mul (Regular.param.mul (.const _))

omit [Fintype ι] in
theorem Entries.radial (h : Entries R) (v : Point) (n : ℕ) (i : ι) :
    Regular (fun x => R v n x i) := by
  obtain ⟨f,e⟩ := h n i
  exact (regular f v).congr (fun x a => (e v x a).symm)

omit [Fintype ι] in
theorem Entries.moved (h : Entries R) (p : ℕ) (i : ι) :
    Entries (fun v => eliminate (R v) p i) := by
  intro n j
  obtain ⟨a,u⟩ := h p i
  obtain ⟨b,w⟩ := h n j
  obtain ⟨d,k⟩ := h n i
  obtain ⟨e,l⟩ := h p j
  refine ⟨a*b-d*e,fun v x g => ?_⟩
  simp only [eliminate,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,u v x g,w v x g,
    k v x g,l v x g,map_sub,map_mul]

omit [Fintype ι] in
theorem Entries.generic (h : Entries R) {v : Point} {n : ℕ} {x : ℝ} {i : ι}
    (a : 0 < x) (b : R v n x i ≠ 0) : ∀ᶠ w in RealPhase.generic, R w n 1 i ≠ 0 := by
  obtain ⟨f,u⟩ := h n i
  refine ⟨f,?_,?_⟩
  · intro z
    exact b (by rw [u v x a,z,map_zero])
  · intro w e
    change R w n 1 i ≠ 0
    rwa [u w 1 one_pos,one_smul]

theorem uniform (s : Finset ι) (h : Entries R)
    (j : ∀ v n x, 0 < x → ∀ i, i ∉ s → R v n x i = 0) :
    ∀ᶠ v in RealPhase.generic, Lifts (R v) 1 := by
  classical
  induction s using Finset.strongInductionOn generalizing R with
  | _ s ih =>
    by_cases g : ∀ v n x, 0 < x → ∀ i, R v n x i = 0
    · exact Eventually.of_forall fun v => Lifts.zero (g v) _
    push Not at g
    obtain ⟨v,p,a,ha,i,hi⟩ := g
    have u : i ∈ s := Classical.byContradiction (fun w => hi (j v p a ha i w))
    have z (w : Point) (n) (x : ℝ) (hx : 0 < x) (r : ι) (e : r ∉ s.erase i) :
        eliminate (R w) p i n x r = 0 := by
      by_cases b : r = i
      · subst r
        exact eliminate_zero _ _ _ _ _
      have nmem : r ∉ s := fun l => e (Finset.mem_erase.mpr ⟨b,l⟩)
      simp only [eliminate, Pi.sub_apply, Pi.smul_apply,j w n x hx r nmem,
        j w p x hx r nmem, smul_zero, sub_self]
    have f := ih _ (Finset.erase_ssubset u) (h.moved p i) z
    filter_upwards [f,h.generic ha hi] with w k b
    exact k.back (h.radial w) b

theorem lifts (h : Entries R) :
    ∀ᶠ v in RealPhase.generic, Lifts (R v) 1 :=
  uniform Finset.univ h (by simp)

end
end Three.ScaleField
