module

public import LinePairs.Pin

@[expose] public section
namespace LinePairs
noncomputable section
open LineRadial LineVary LineBuild LineGrain LineScale LineMarks Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {p : Params K}

private theorem narrow (i : I) (h : Data p d) (r : Admissible p)
    (a : p.a=0) (l : p.d=0) (z : evenMoment d 2=0)
    (g : high8 p=0) (q : high9 p=0) : Bound d 18 := by
  have v := (r.physical a l).1
  by_cases b : low7 p=0
  · by_cases w : low8 p=0
    · have c : (foot (screen d 9)).coeff 0≠0 := by
        rw [intercept]
        change (atZero d 9).coeff 0≠0
        rw [(ninth i h a l).1]
        exact fun e=>impossible r a l b w e q
      refine weaken (across i h v a l _ (bound9 d) c ?_) (by decide)
      intro x y e
      have f:=e 9 (by decide) (by decide)
      rwa [at9 i h a l z,q,zero_mul,add_zero] at f
    have c : (foot (screen d 8)).coeff 0≠0 := by
      rw [intercept]
      change (atZero d 8).coeff 0≠0
      rwa [(eight i h).1]
    refine weaken (across i h v a l _ (bound8 d) c ?_) (by decide)
    intro x y e
    have f:=e 8 (by decide) (by decide)
    rwa [at8 i h,g,zero_mul,add_zero] at f
  refine vacuous _ ?_
  intro x y e
  have f:=e 7 (by decide) (by decide)
  rw [at7 i h a l,z,mul_zero,zero_div,sub_zero] at f
  exact b f

/-- At most eighteen pairs satisfy all divided rows through order 23.
The table and parameters are fixed. No real positivity is used after
the explicitly stated moment conditions in Admissible. -/
theorem eighteen (i : I) (h : Data p d) (r : Admissible p) : Bound d 18 := by
  by_cases f : low6 p=0
  · by_cases g : high8 p=0
    · obtain ⟨a,l⟩:=forced f g
      by_cases z : evenMoment d 2=0
      · by_cases q : high9 p=0
        · exact narrow i h r a l z g q
        refine pinned i h r (bound9 d) q ?_
        intro x y e
        rw [←at9 i h a l z]
        exact e 9 (by decide) (by decide)
      exact weaken (one_width i h (r.physical a l).1 a l z) (by decide)
    refine pinned i h r (bound8 d) g ?_
    intro x y e
    rw [←at8 i h]
    exact e 8 (by decide) (by decide)
  refine vacuous _ ?_
  intro x y e
  exact f ((at6 i h x y).symm.trans (e 6 (by decide) (by decide)))

/-- The count applies to the scale pairs of all planar normalized series,
regardless of the choice of either sign for the two underlying lengths. -/
theorem scales (i : I) (h : Data p d) (a : Admissible p) :
    ∃ s : Finset (K × K), s.card ≤ 18 ∧
      ∀ r w, r≠0 → ∀ q : Flight I K, Base d q r w → vol q=0 → (r,w)∈s := by
  obtain ⟨s,t,u⟩:=eighteen i h a
  exact ⟨s,t,fun r w n _ e f=>u r w (necessary i e h n f)⟩

#print axioms eighteen
#print axioms scales

end

end LinePairs
