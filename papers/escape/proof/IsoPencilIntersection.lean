import IsoPencilAxis

/-! Different prime closures intersect in the same radial midpoint states. -/
namespace Three.IsoPencil
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial LineLaunch IsoSample IsoDegrees
variable {m : Data} {h t u : ℝ} {r b : Snapshot} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


def branch (m : Data) (h t : ℝ) := hull m (launch m h t)

def core (m : Data) (h : ℝ) :=
  {b | Place.Test m h .x (fun W T => W=Place.bearing .x (start m h).pair ∧ T=0) b}

lemma tests (a : m.m₁=m.m₂) (h t : ℝ) (b : Snapshot) : b∈branch m h t ↔
    Place.Test m h .x (IsoHull.ref .x (launch m h t)) b :=
  (IsoHull.complete (shell a h t) (leaving m h t) (symmetry a h t) (unequal m h t)).test b

theorem included (a : m.m₁=m.m₂) (h t : ℝ) : core m h ⊆ branch m h t := by
  intro b j
  have g {W T : V ℝ} (l : W=Place.bearing .x (start m h).pair ∧ T=0) :
      IsoHull.ref .x (launch m h t) W T := ⟨l.1,Or.inl ⟨0,l.2.trans (zero_smul _ _).symm⟩⟩
  exact (tests a h t b).mpr ⟨j.valid,j.energy,j.arms,j.base,j.line,j.right,g j.altitude,g j.rate⟩

theorem intersection (a : m.m₁=m.m₂) (h : ℝ) (ne : t≠u) :
    branch m h t ∩ branch m h u=core m h := by
  apply Set.Subset.antisymm _ (Set.subset_inter (included a h t) (included a h u))
  rintro b ⟨i,j⟩
  have y:=(tests a h t b).mp i
  have z:=(tests a h u b).mp j
  exact ⟨y.valid,y.energy,y.arms,y.base,y.line,y.right,
    ⟨y.altitude.1,transverse ne y.altitude z.altitude⟩,
    ⟨y.rate.1,transverse ne y.rate z.rate⟩⟩

theorem separated (a : m.m₁=m.m₂) (h : ℝ) (ne : t≠u) :
    launch m h t ∉ branch m h u := by
  intro j
  have y : launch m h t∈core m h := (intersection a h ne) ▸
    (show launch m h t∈branch m h t ∩ branch m h u from ⟨seed (valid a h t),j⟩)
  exact (motion m h t).2.2.ne' (congrFun y.rate.2 1)

end
end Three.IsoPencil
