module

public import LineHinge.Direction
public import LineEven.Physical

@[expose] public section
namespace LineHinge
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineGuard LineSeries

open Four Tilt Horizon Beam Strait Filter Topology Set EqualStep
open LineChart (Frame)

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 67] {G : Frame}
  {m : Label→ℝ} {I : Set ℝ} {Q V₀ : ℝ → Four.Row Label ℝ} {U B : Four.Row Label ℝ}
  {x y z : Tilt.V ℝ} {σ α γ ν p δ t : ℝ}

lemma active (n : Close A G) (d : G.v=G.u+2) (k : δ≠0) (v : t/δ∈A)
    (b : ¬LineCensus.PairedOrder m)
    (h : Central m I Q V₀ U B ν) (flat : ∀ᶠ r in atTop,leanOn (Q r))
    (fr : Oblique U B x y z σ α 0 γ G.u G.v)
    (e : ∀ i,axis B 0 y i=p*sites G.u G.v i+shape δ t i) : False := by
  have a:=fr.eq h.inward
  have l:=a.positive (LineBasis.scaled_pos h.run.mass) G.first G.last
  have f:=LineBasis.portrait_family h flat fr e
  have r:=LineZero.off G.first G.last (by linarith) b h flat fr e
  have j:=f.adjust (inv_ne_zero (LineZero.unit_ne f.depth))
  simp only [inv_mul_eq_div,LineZero.point,LineZero.unit,k,ite_false,div_self k] at j r
  exact horizontal n d v a l.ne' j r

lemma no_zero (h : Ready G) (d : G.v=G.u+2)
    (b : ¬LineCensus.PairedOrder m) (o : InOrder U G.u G.v)
    (a : LineZero.Turn m I Q V₀ U B) : False := by
  obtain ⟨ν,x,y,z,σ,α,γ,hc,fr⟩:=LineZero.prepare a b o G.first G.last
  obtain ⟨p,δ,t,_,w⟩:=fr.pose
  have e:=(w 1 one_ne_zero).eqn
  simp only [inv_one,one_mul] at e
  obtain ⟨A,_,n⟩:=h
  rcases choose n (LineBasis.portrait_family hc a.latePlane fr e).depth with ⟨l,v⟩|⟨l,v⟩
  · exact active n d l v b hc a.latePlane fr e
  refine active n d l v (Frame.paired_after b) (Frame.reverse_central hc) ?_
    (Frame.reverse_oblique d fr) (Frame.reverse_shape d e)
  filter_upwards [a.latePlane] with s hs
  obtain ⟨v,hv,r⟩:=hs
  exact ⟨v,hv,fun i j=>r (EqualStep.flip i) (EqualStep.flip j)⟩

/-- Equal outer gaps. For all masses the absence of a fixed plane normal
forces both reflected mass equalities. The hypotheses on the two places
are independent of the masses and all launch data. -/
theorem ordinary (c : LineEven.Chart G) (h : Ready G) (d : G.v=G.u+2)
    (s : Separate m I Q V₀ U) (o : InOrder U G.u G.v)
    (f : ∀ᶠ r in atTop,leanOn (Q r)) : Plane I Q ∨ LineCensus.PairedOrder m := by
  by_cases r : Plane I Q
  · exact .inl r
  right
  by_contra n
  obtain ⟨B,g⟩:=s.constant
  have y:=((LineEven.necessary c d n s o f r).2 B g 0).mpr rfl
  exact no_zero h d n o ⟨s,g,f,r,y⟩

theorem progression (s : Separate m I Q V₀ U) (o : InOrder U 4 6)
    (f : ∀ᶠ r in atTop,leanOn (Q r)) : Plane I Q ∨ LineCensus.PairedOrder m := by
  obtain ⟨A,p⟩:=one_place
  exact ordinary LineEven.exact_sites ⟨A,p,.nat 4,.nat 6⟩ (by norm_num) s o f

lemma place (r : Transcendental ℚ G.u) (d : G.v=G.u+2) : Ready G := by
  have b : AlgebraicIndependent ℚ (fun _ : Unit=>G.u) :=
    algebraicIndependent_unique_type_iff.mpr r
  obtain ⟨A,c,h⟩:=prescribe b (fun _=>4)
  have t : Red A G.u 4 := by
    unfold Red
    rw [map_ofNat]
    simpa only [Nat.cast_ofNat] using h ()
  refine ⟨A,c,t,?_⟩
  rw [d,show (6:F)=4+2 by decide]
  exact t.add (.nat 2)

theorem transcendental (a : Transcendental ℚ G.u) (d : G.v=G.u+2)
    (s : Separate m I Q V₀ U) (o : InOrder U G.u G.v)
    (f : ∀ᶠ r in atTop,leanOn (Q r)) : Plane I Q ∨ LineCensus.PairedOrder m :=
  ordinary (LineEven.from_transcendental a d) (place a d) d s o f

end

end LineHinge
