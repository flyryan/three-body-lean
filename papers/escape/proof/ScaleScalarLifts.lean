import ScaleScalarTrack

/-! Every relation at a transcendental speed admits a continuation by regular functions. -/
namespace Three.ScaleScalar
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open MvPolynomial
variable {K : Subfield ℝ} {α : Type} {m : Data} {e : Edge} {n : ℕ} {c : Fin n → ℝ}
open Sampled
open ScaleRay ScaleField
variable {q v : Point} {x : ℝ} {ι : Type} [Fintype ι]

variable {R : ℕ → ℝ → ι → ℝ}

omit [Fintype ι] in
theorem moving (g : ∀ n i, Track K (fun x => R n x i)) (p : ℕ) (i : ι) :
    ∀ n j, Track K (fun x => eliminate R p i n x j) := by
  intro n j
  exact ((g p i).mul (g n j)).sub ((g n i).mul (g p j))

theorem pivot (s : Finset ι) (a : 0 < x) (b : Transcendental K x)
    (g : ∀ n i, Track K (fun x => R n x i))
    (h : ∀ n i, Regular (fun x => R n x i))
    (j : ∀ n y, 0 < y → ∀ i, i ∉ s → R n y i = 0) :
    Lifts R x := by
  classical
  induction s using Finset.strongInductionOn generalizing R with
  | _ s ih =>
    by_cases t : ∀ n y, 0 < y → ∀ i, R n y i = 0
    · exact .zero t x
    push Not at t
    obtain ⟨p,y,hy,i,hi⟩ := t
    have u : i ∈ s := Classical.byContradiction (fun w => hi (j p y hy i w))
    have z (n) (r : ℝ) (hr : 0 < r) (k : ι) (e : k ∉ s.erase i) :
        eliminate R p i n r k = 0 := by
      by_cases f : k = i
      · subst k
        exact eliminate_zero _ _ _ _ _
      have w : k ∉ s := fun d => e (Finset.mem_erase.mpr ⟨f,d⟩)
      simp only [eliminate,Pi.sub_apply,Pi.smul_apply,j n r hr k w,j p r hr k w,
        smul_zero,sub_self]
    have d := ih _ (Finset.erase_ssubset u) (moving g p i) (regularEntry h p i) z
    exact d.back h ((g p i).survives a b hy hi)

theorem lifts_at (a : 0 < x) (b : Transcendental K x)
    (g : ∀ n i, Track K (fun x => R n x i))
    (h : ∀ n i, Regular (fun x => R n x i)) : Lifts R x :=
  pivot Finset.univ a b g h (by simp)

end
end Three.ScaleScalar
