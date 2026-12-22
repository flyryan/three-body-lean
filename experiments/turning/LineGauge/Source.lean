module

public import LineGauge.Normalize

@[expose] public section
namespace LineGauge
noncomputable section
open scoped Matrix Classical
open Four (Label)
open LineJet LineRibbon LineAdapt LineBasis Beam Strait LineGuard

open LineFold LineRecast
open Four Tilt Horizon Filter Topology Set

lemma preserve {u : ℝ} {m : List4} (z : u≠0)
    (n : ¬LineCensus.PairedOrder m) : ¬LineCensus.PairedOrder (u • m) := by
  rintro ⟨a,b⟩
  exact n ⟨mul_left_cancel₀ z a,mul_left_cancel₀ z b⟩

/-- A zero-shear turn in an unpaired order yields a mass normalization
with unit central rate. The direction lies in one of two real charts. -/
theorem source {m : List4} {I : Set ℝ} {Q V₀ : ℝ→Four.Row Label ℝ}
    {U B : Four.Row Label ℝ} {G : LineChart.Frame}
    (d : 2≤G.v-G.u) (n : ¬LineCensus.PairedOrder m)
    (o : InOrder U G.u G.v) (t : LineZero.Turn m I Q V₀ U B) :
    ∃ (μ : List4) (b : Bool) (s : ℝ), (∀ i,0<μ i) ∧ ¬LineCensus.PairedOrder μ ∧
      Spans μ G.X (arm b s) := by
  obtain ⟨ν,x,y,z,σ,α,γ,hc,fr⟩:=LineZero.prepare t n o G.first G.last
  obtain ⟨p,δ,k,_,w⟩:=fr.pose
  have eq:=(w 1 one_ne_zero).eqn
  simp only [inv_one,one_mul] at eq
  have a:=fr.eq hc.inward
  have v:=LineBasis.scaled_pos t.run.mass
  have l:=a.positive v G.first G.last
  obtain ⟨b,s,e⟩:=direction (G:=G) a l.ne' (LineBasis.portrait_family hc t.latePlane fr eq)
    (LineZero.off G.first G.last d n hc t.latePlane fr eq)
  exact ⟨_,b,s,fun i=>mul_pos (inv_pos.mpr l) (v i),
    preserve (inv_ne_zero l.ne') (LineBasis.no_pair (t.run.mass 0) n),e⟩

end
end LineGauge
