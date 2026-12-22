module

public import LineGauge.Rescale
public import LineAdapt.Scale

@[expose] public section
namespace LineGauge
noncomputable section
open scoped Matrix Classical
open Four (Label)
open LineJet LineRibbon LineAdapt LineBasis Beam Strait LineGuard

open LineFold LineRecast

theorem normalize {S : Site} {a p g : ℝ} (h : S.Center) (f : S.From a 1 p g)
    (e : S.active) (l : S.l≠0) : Spans (S.l⁻¹ • S.m) S.G.X (arm S.b S.t) := by
  have z := inv_ne_zero l
  have j : (S.stretch S.l⁻¹).Center := by
    have b:=Balanced.grav h
    change gravity S.m S.G.X S.G.X=(-S.l) • S.G.X at b
    have q : gravity (S.l⁻¹ • S.m) S.G.X S.G.X=(-(S.l⁻¹*S.l)) • S.G.X := by
      unfold gravity at b ⊢
      rw [LineFibre.vary_mass,b,smul_smul,mul_neg]
    exact fun i=>congrFun q i
  apply launch j (vary f z) _ (inv_mul_cancel₀ l)
  intro v
  have c:=(S.stretch S.l⁻¹).bend_read
  rw [v,mul_zero] at c
  change LineGuard.bend S.G.X (arm S.b S.t) (gravity (S.l⁻¹ • S.m) S.G.X)=0 at c
  unfold LineGuard.bend gravity at c
  rw [LineFibre.vary_mass,bracket_scale₃] at c
  exact (mul_ne_zero z e) c

open EqualStep

theorem direction {G : LineChart.Frame} {m : List4} {l a δ t p g : ℝ}
    (h : Balanced m G.u G.v l) (q : l≠0)
    (f : Family m G.u G.v l a 0 δ t p g)
    (e : let E:=LineZero.point δ t
         LineGuard.bend G.X (shape E.1 E.2) (gravity m G.X)≠0) :
    ∃ b s, Spans (l⁻¹ • m) G.X (arm b s) := by
  have y:=f.adjust (inv_ne_zero (LineZero.unit_ne f.depth))
  simp only [inv_mul_eq_div] at y
  by_cases k:δ=0
  · subst δ
    have j:=f.depth.resolve_left (not_not.mpr rfl)
    simp only [LineZero.point,LineZero.unit,ite_true,zero_div,div_self j] at y e
    let S : Site:=⟨G,m,l,true,0⟩
    have u : S.From (a/t) 1 (p/t) (g/t) := by
      unfold Site.From
      rw [one_mul,one_mul]
      exact y
    exact ⟨true,0,normalize (S:=S) h u e q⟩
  simp only [LineZero.point,LineZero.unit,k,ite_false,div_self k] at y e
  let S : Site:=⟨G,m,l,false,t/δ⟩
  have u : S.From (a/δ) 1 (p/δ) (g/δ) := by
    unfold Site.From
    rw [one_mul,one_mul]
    exact y
  exact ⟨false,t/δ,normalize (S:=S) h u e q⟩

end
end LineGauge
