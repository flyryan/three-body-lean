module

public import LineAtlas.Reflection

@[expose] public section
namespace LineAtlas
noncomputable section
open scoped Matrix Classical
open LineGrid LineChart LineGuard LineSite


open Four Tilt Horizon Beam Strait Filter Topology Set
variable {m : Label→ℝ} {I : Set ℝ} {Q V₀ : ℝ→Four.Row Label ℝ}
  {U B : Four.Row Label ℝ} {F : LineChart.Frame} {β : ℝ}

/-- Prescribing a valid ordered site chart is enough. No assumption
is made about pairings, distinct masses or their residues. -/
theorem zero_shear (h : Chart F) (d : 2≤F.v-F.u)
    (s : Separate m I Q V₀ U) (o : InOrder U F.u F.v)
    (f : ∀ᶠ r in atTop,leanOn (Q r)) (w : ¬Plane I Q)
    (b : Gives m Q U B) (k : Slope U B β) : β=0 := by
  by_contra j
  have n:=(force_class h o s f w).1
  obtain ⟨_,ν,x,y,z,σ,α,γ,hc,r⟩:=LineNormal.prepare s b f w n o F.first F.last k j
  obtain ⟨p,δ,t,_,u⟩:=r.pose
  have eq:=(u 1 one_ne_zero).eqn
  simp only [inv_one,one_mul] at eq
  exact impossible h (Frame.physical h.regular d n hc f r (by norm_num) eq)

theorem necessary (h : Chart F) (d : 2≤F.v-F.u)
    (s : Separate m I Q V₀ U) (o : InOrder U F.u F.v)
    (f : ∀ᶠ r in atTop,leanOn (Q r)) (w : ¬Plane I Q) :
    ¬LineCensus.PairedOrder m ∧ ¬Beam.Independent m U ∧
      ∀ B,Gives m Q U B → ∀ β, Slope U B β ↔ β=0 := by
  obtain ⟨n,t⟩:=force_class h o s f w
  refine ⟨n,t,?_⟩
  unfold Beam.Independent at t
  obtain ⟨μ,v⟩:=not_not.mp t
  intro B g b
  obtain ⟨a,k⟩:=Firth.normalize s g f (μ:=μ) v w 0 (o.straight s.away)
  exact ⟨zero_shear h d s o f w g,fun e=>(show a=b from
    (zero_shear h d s o f w g k).trans e.symm) ▸ k⟩

/-- Version with no offset or frame chosen beforehand. -/
theorem ordinary (h : Chart F) (d : 2≤F.v-F.u)
    (s : Separate m I Q V₀ U) (o : InOrder U F.u F.v)
    (f : ∀ᶠ r in atTop,leanOn (Q r)) :
    Plane I Q ∨ ¬LineCensus.PairedOrder m ∧ ∃ B,Gives m Q U B ∧ Slope U B 0 := by
  apply or_iff_not_imp_left.mpr
  intro w
  obtain ⟨B,g⟩:=s.constant
  have r:=necessary h d s o f w
  exact ⟨r.1,_,g,(r.2.2 B g 0).mpr rfl⟩

theorem fixed (s : Separate m I Q V₀ U) (o : InOrder U 3 6)
    (f : ∀ᶠ r in atTop,leanOn (Q r)) :
    Plane I Q ∨ ¬LineCensus.PairedOrder m ∧ ∃ B,Gives m Q U B ∧ Slope U B 0 :=
  ordinary exact_sites (by change (2:ℝ)≤6-3;norm_num) s o f

theorem independent (h : AlgebraicIndependent ℚ ![F.u,F.v]) (d : 2≤F.v-F.u)
    (s : Separate m I Q V₀ U) (o : InOrder U F.u F.v)
    (f : ∀ᶠ r in atTop,leanOn (Q r)) :
    Plane I Q ∨ ¬LineCensus.PairedOrder m ∧ ∃ B,Gives m Q U B ∧ Slope U B 0 :=
  ordinary (generic h) d s o f

end

end LineAtlas
