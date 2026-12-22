import SpaceRatioPrime

/-! A one-snapshot criterion on any ordinary three-dimensional motion. -/
namespace Three.SpaceRatio
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RealPhase.Data.Trace RatioVertex RatioTrace Ruler Symmetry
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ} {a : ℝ} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {n : V ℝ} {k : ℝ} {z : Snapshot}


theorem ordinary (c : m.CartesianMotion I p v) (u : s∈I) (ha : 0<a) (e : a≠1) :
    (∀ t'∈I,shape t a (p t',v t')) ↔
      shape t a (p s,v s) ∧ LineLaunch.test m (p s,v s) := by
  refine ⟨fun g=>⟨g s u,?_⟩,fun ⟨d,l⟩=>RatioLaunch.carry c u l d⟩
  have q : (equationsOf (arc I p v)).IsPrime:=by rw [exact_ideal c u];exact Trace.prime _ _
  apply (LineLaunch.on_motion c u).mpr
  apply common (Trace.valid c) q (stable c) ha e (t:=t)
  rintro _ ⟨t',i,rfl⟩
  exact g _ i

theorem preserved (b : ∀ r∈S,m.Valid r) (d : m.Persists S)
    (ha : 0<a) (e : a≠1) (g : ∀ r∈S,shape t a r) :
    ∀ r∈S,LineLaunch.test m r := by
  intro r i
  obtain ⟨J,q,w,j,x₁,x₂,c⟩:=m.local_existence (b _ i)
  have k : (q 0,w 0)=r:=Prod.ext x₁ x₂
  rw [←k] at i ⊢
  exact ((ordinary (t:=t) c j ha e).mp (fun _ h=>g _ (d c j h i))).2

theorem launch (b : m.Valid r) (ha : 0<a) (e : a≠1) :
    (∃ I p v,m.CartesianMotion I p v ∧ (0:ℝ)∈I ∧ (p 0,v 0)=r ∧
      ∀ t'∈I,shape t a (p t',v t')) ↔ shape t a r ∧ LineLaunch.test m r := by
  constructor
  · rintro ⟨I,p,v,c,u,rfl,f⟩
    exact (ordinary c u ha e).mp f
  obtain ⟨J,q,w,j,x₁,x₂,c⟩:=m.local_existence b
  have k:(q 0,w 0)=r:=Prod.ext x₁ x₂
  intro h₀
  exact ⟨J,q,w,c,j,k,(ordinary c j ha e).mpr (k.symm ▸ h₀)⟩

end
end Three.SpaceRatio
