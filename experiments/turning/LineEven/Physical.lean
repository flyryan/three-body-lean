module

public import LineEven.Obstruction
public import LineAtlas.Reflection

@[expose] public section
namespace LineEven
noncomputable section
open scoped Matrix Classical
open Four Tilt Horizon Beam Strait Filter Topology Set LineGuard
open LineSite (K31 Falls inject31 prescribeAt)
open LineChart (Frame)
variable {m : Label→ℝ} {I : Set ℝ} {Q V₀ : ℝ→Four.Row Label ℝ}
  {U B : Four.Row Label ℝ} {F : Frame} {β : ℝ}

lemma of_first {A : ValuationSubring ℝ} [CharP (FieldAt A) 31]
    (h : Falls A F.u 4) (d : F.v=F.u+2) : Near A F := by
  refine ⟨h,?_⟩
  rw [d]
  exact (h.add (.nat 2)).val (by decide +kernel)

theorem from_transcendental (r : Transcendental ℚ F.u) (d : F.v=F.u+2) : Chart F := by
  have b : AlgebraicIndependent ℚ (fun _ : Unit=>F.u) :=
    algebraicIndependent_unique_type_iff.mpr r
  obtain ⟨A,c,h⟩:=prescribeAt b (fun _=>4)
  have t : Falls A F.u 4 := by
    unfold Falls
    rw [map_ofNat]
    simpa only [Nat.cast_ofNat] using h ()
  exact ⟨A,c,of_first t d⟩

theorem zero_shear (h : Chart F) (d : F.v=F.u+2) (n : ¬LineCensus.PairedOrder m)
    (s : Separate m I Q V₀ U) (o : InOrder U F.u F.v)
    (f : ∀ᶠ r in atTop,leanOn (Q r)) (w : ¬Plane I Q)
    (b : Gives m Q U B) (k : Slope U B β) : β=0 := by
  by_contra j
  obtain ⟨_,ν,x,y,z,σ,α,γ,hc,r⟩:=LineNormal.prepare s b f w n o F.first F.last k j
  obtain ⟨p,δ,t,_,u⟩:=r.pose
  have eq:=(u 1 one_ne_zero).eqn
  simp only [inv_one,one_mul] at eq
  obtain ⟨A,_,a⟩:=h
  have u₄ : Over A F.u 4 := by simpa only [Nat.cast_ofNat] using a.x.value 4 (by decide)
  have nr : (2:FieldAt A)≠0 := by
    have m₂ : inject31 (FieldAt A) 2 ≠ 0 := (map_ne_zero _).mpr (by decide)
    simpa only [map_ofNat] using m₂
  obtain ⟨_,e,g⟩:=Frame.pivot_regular a.regular d u₄ nr n hc f r (by norm_num) eq
  exact impossible a d e g

theorem necessary (h : Chart F) (d : F.v=F.u+2) (n : ¬LineCensus.PairedOrder m)
    (s : Separate m I Q V₀ U) (o : InOrder U F.u F.v)
    (f : ∀ᶠ r in atTop,leanOn (Q r)) (w : ¬Plane I Q) :
    ¬Beam.Independent m U ∧ ∀ B,Gives m Q U B → ∀ β, Slope U B β ↔ β=0 := by
  obtain ⟨x,l,u,r⟩:=LineAtlas.orient o s.away
  have t : Separate (fun i=>1*m i) I Q V₀ U:=by simpa using s
  have a:=(LineCensus.alternative zero_lt_one s.run.mass t f w l u r).resolve_left
    (fun g=>n g.1)
  have z : ¬Beam.Independent m U:=by simpa using (LineCensus.steady_iff l u _).mp a.2
  refine ⟨z,?_⟩
  unfold Beam.Independent at z
  obtain ⟨μ,v⟩:=not_not.mp z
  intro B g b
  obtain ⟨α,k⟩:=Firth.normalize s g f (μ:=μ) v w 0 (o.straight s.away)
  exact ⟨zero_shear h d n s o f w g,fun e=>(show α=b from
    (zero_shear h d n s o f w g k).trans e.symm) ▸ k⟩

theorem ordinary (h : Chart F) (d : F.v=F.u+2)
    (s : Separate m I Q V₀ U) (o : InOrder U F.u F.v)
    (f : ∀ᶠ r in atTop,leanOn (Q r)) :
    Plane I Q ∨ LineCensus.PairedOrder m ∨ ∃ B,Gives m Q U B ∧ Slope U B 0 := by
  apply or_iff_not_imp_left.mpr
  intro w
  apply or_iff_not_imp_left.mpr
  intro n
  obtain ⟨B,g⟩:=s.constant
  exact ⟨_,g,((necessary h d n s o f w).2 B g 0).mpr rfl⟩

theorem progression (s : Separate m I Q V₀ U) (o : InOrder U 4 6)
    (f : ∀ᶠ r in atTop,leanOn (Q r)) :
    Plane I Q ∨ LineCensus.PairedOrder m ∨ ∃ B,Gives m Q U B ∧ Slope U B 0 :=
  ordinary exact_sites (by norm_num) s o f

theorem transcendental (h : Transcendental ℚ F.u) (d : F.v=F.u+2)
    (s : Separate m I Q V₀ U) (o : InOrder U F.u F.v)
    (f : ∀ᶠ r in atTop,leanOn (Q r)) :
    Plane I Q ∨ LineCensus.PairedOrder m ∨ ∃ B,Gives m Q U B ∧ Slope U B 0 :=
  ordinary (from_transcendental h d) d s o f

end

end LineEven
