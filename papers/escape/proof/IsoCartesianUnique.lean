import IsoCartesianLaunch

/-! Two different choices on a whole interval force equilateral motion. -/
namespace Three.IsoCartesian
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Axial IsoSample
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {t : Edge} {F : E → E} {r : Snapshot}


lemma two {r : Snapshot} {a b : Edge} (i : a≠b) (x : equalAt a r) (y : equalAt b r) :
    ∀ e f,RealPhase.dist r.1.pair e=RealPhase.dist r.1.pair f := by
  apply all_lengths a _ x
  cases a <;> cases b <;> simp only [ne_eq,not_true_eq_false,reduceCtorEq,equalAt,Axial.left,
    Axial.right] at i x y ⊢ <;> first
      | exact y
      | exact y.symm
      | exact y.trans x.symm
      | exact y.symm.trans x.symm

lemma unambiguous {a b : Edge} (v : m.Valid r) (i : a≠b) (x : test m a r) (y : test m b r) :
    IsoEqual.test r :=
  (IsoEqual.exact_hull v).mp fun _ k=>
    two i ((hull_iff v).mpr x _ k) ((hull_iff v).mpr y _ k)

theorem invariant_iff (v : ∀ r∈S,m.Valid r) (u : m.Persists S) :
    detected S ↔ ∀ r∈S,∃ t,test m t r := by
  constructor
  · intro a r i
    obtain ⟨I,p,f,n,b,e,c⟩:=m.local_existence (v r i)
    have h : (p 0,f 0)=r:=Prod.ext b e
    have k : detected (arc I p f) := by
      rintro _ ⟨s,j,rfl⟩
      exact a _ (u c n j (h.symm ▸ i))
    rw [←h]
    exact (arc_iff c n).mp k
  intro a r i
  obtain ⟨t,w⟩:=a r i
  exact ⟨t,(hull_iff (v r i)).mpr w r (seed (v r i))⟩

end
end Three.IsoCartesian
