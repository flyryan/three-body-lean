module

public import LineAdapt.Two
public import LineFibre.Short
public import LineAtlas.Physical

@[expose] public section
namespace LineAdapt
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineFold


open Four Tilt Horizon Beam Strait Filter Topology Set LineGuard
variable {m : Label→ℝ} {I : Set ℝ} {Q V₀ : ℝ→Four.Row Label ℝ}
  {U B : Four.Row Label ℝ} {G : LineChart.Frame}

/-- A place of the ordered velocity diagram at 67 excludes zero shear for
an unpaired order. Either coordinate of the direction may vanish. -/
theorem no_zero (h : Chart G) (d : 2≤G.v-G.u) (n : ¬LineCensus.PairedOrder m)
    (o : InOrder U G.u G.v) (t : LineZero.Turn m I Q V₀ U B) : False := by
  obtain ⟨ν,x,y,z,σ,α,γ,hc,fr⟩:=LineZero.prepare t n o G.first G.last
  obtain ⟨p,δ,k,_,w⟩:=fr.pose
  have eq:=(w 1 one_ne_zero).eqn
  simp only [inv_one,one_mul] at eq
  have a:=fr.eq hc.inward
  have l:=a.positive (LineBasis.scaled_pos t.run.mass) G.first G.last
  exact impossible h a l.ne' (LineBasis.portrait_family hc t.latePlane fr eq)
    (LineZero.off G.first G.last d n hc t.latePlane fr eq)

/-- Two specializations of the normalized sites force a common plane normal
for the relative positions throughout the original time interval. No mass restriction beyond the
one in Separate, and no supplied intercept or shear. -/
theorem ordinary (c : LineSite.Chart G) (h : Chart G) (d : 2≤G.v-G.u)
    (s : Separate m I Q V₀ U) (o : InOrder U G.u G.v)
    (f : ∀ᶠ r in atTop,leanOn (Q r)) : Plane I Q := by
  rcases LineAtlas.ordinary c d s o f with p|⟨n,B,b,y⟩
  · exact p
  by_contra w
  exact no_zero h d n o ⟨s,b,f,w,y⟩

theorem fixed (s : Separate m I Q V₀ U) (o : InOrder U 3 6)
    (f : ∀ᶠ r in atTop,leanOn (Q r)) : Plane I Q :=
  ordinary LineSite.exact_sites exact_sites (by change (2:ℝ)≤6-3;norm_num) s o f

theorem independent (a : AlgebraicIndependent ℚ ![G.u,G.v]) (d : 2≤G.v-G.u)
    (s : Separate m I Q V₀ U) (o : InOrder U G.u G.v)
    (f : ∀ᶠ r in atTop,leanOn (Q r)) : Plane I Q :=
  ordinary (LineSite.generic a) (generic a) d s o f

theorem necessary (d : 2≤G.v-G.u)
    (s : Separate m I Q V₀ U) (o : InOrder U G.u G.v)
    (f : ∀ᶠ r in atTop,leanOn (Q r)) (w : ¬Plane I Q) :
    ¬AlgebraicIndependent ℚ ![G.u,G.v] ∧ ¬(LineSite.Chart G ∧ Chart G) :=
  ⟨fun a=>w (independent a d s o f),fun l=>w (ordinary l.1 l.2 d s o f)⟩

end

end LineAdapt
