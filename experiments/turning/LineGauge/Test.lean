module

public import LineGauge.Raw
public import LineGauge.Extract

@[expose] public section
namespace LineGauge
noncomputable section
open scoped Matrix Classical
open Four (Label)
open LineJet LineRibbon LineAdapt LineBasis Beam Strait LineGuard

open Rows

/-- All quantities in this test are evaluated directly from the four
ordered masses, the middle gap and the chosen projective direction. -/
structure Accepted (m : List4) (r : ℝ) (b : Bool) (e : ℝ) : Prop where
  positive : ∀ i,0<m i
  unpaired : ¬LineCensus.PairedOrder m
  exceptional : b=true → e=0
  balance : ∀ i, w m r b e 0 0 i - w m r b e 0 0 0= -x r i
  live : moment m r b e 1 0 .third≠0
  equations : LineApex.Tests (Model.values (moment m r b e)) (Model.last (moment m r b e))

theorem compute {m : List4} {r e : ℝ} {b : Bool} (hr : 0<r)
    (h : ∀ i,0<m i) (n : ¬LineCensus.PairedOrder m)
    (a : b=true → e=0) (u : Spans m (x r) (chart b e)) :
    Accepted m r b e := by
  obtain ⟨_,_,_,k⟩:=u 1 one_ne_zero
  have v:=Rows.nonzero hr k
  obtain ⟨p,Z,s,t⟩:=u _ v
  refine ⟨h,n,a,?_,v,?_⟩
  · intro i
    simpa using congrFun (Rows.origin k) i
  have b₀:=Rows.readings hr t rfl
  rw [Rows.fixed_pitch hr t rfl] at b₀
  have eq : direct s=Model.table (moment m r b e) := b₀
  have q:=Model.same_tests t
  unfold Model.before LineApex.readings at q
  rw [eq,t.normalized] at q
  exact q

open Four Tilt Horizon Set

/-- Physical necessity at zero shear on the entire family of equal outer gaps.
In particular there is no assumption about the order of growth of either
metric term, or the nonvanishing of the later elimination pivots. -/
theorem required {m : List4} {I : Set ℝ} {Q V₀ : ℝ→Four.Row Label ℝ}
    {U B : Four.Row Label ℝ} {r : ℝ} (hr : 0<r)
    (n : ¬LineCensus.PairedOrder m)
    (o : InOrder U (2+2*r) (4+2*r)) (t : LineZero.Turn m I Q V₀ U B) :
    ∃ μ b e, Accepted μ r b e := by
  obtain ⟨μ,b,e,h,f,a,u⟩:=extract hr n o t
  exact ⟨μ,b,e,compute hr h f a u⟩

end
end LineGauge
