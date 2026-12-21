module

public import LineFibre.Eligible
public import LineFibre.Scale
public import LineFibre.Reflect

@[expose] public section
namespace LineFibre
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial LinePorts EqualStep
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


open Tilt Horizon Set Filter Topology Strait
variable {m : Col} {I : Set ℝ} {Q V₀ : ℝ → Row Label ℝ} {U B : Row Label ℝ}
  {x y z : Tilt.V ℝ} {α γ u v ν σ p δ t l ω : ℝ}

open LineNormal
open LineZero (point unit)
local notation "M" => LineGuard.mass m
local notation "D" => point δ t
local notation "X₀" => sites u v

lemma standardV (a : Oblique U B x y z σ α 0 γ u v) (m : Col) (ν : ℝ)
    {b : ℝ} (d : b*b=1) :
    (reverseY ((origin a ν).center m U B) b d).vel U=standard u v := by
  funext i
  rw [reverseV,first_col a]
  change ![sites u v i,b*0,0]=_
  rw [mul_zero]
  rfl

lemma standardB (hc : Central m I Q V₀ U B ν) (fr : Oblique U B x y z σ α 0 γ u v)
    (eq : ∀ i,axis B 0 y i=p*X₀ i+shape δ t i)
    (c : TiltOf M u v D=p/unit δ t) (w : unit δ t≠0)
    {b : ℝ} (d : b*b=1) (e : b*(σ * |σ| *unit δ t)=|σ * |σ| *unit δ t|)
    (r : 0<l) :
    (reverseY ((origin fr ν).center m U B) b d).intercept m U B=
      display m u v l D (profile m l σ (unit δ t) γ) := by
  obtain ⟨w₀,w₁⟩:=recover (hc.run.mass 0) r fr.ne w fr.positive
  funext i
  rw [reverseB,second_col fr hc,display,w₀,w₁,←e,formula,interceptY w c eq i]
  funext j
  fin_cases j <;> simp only [Pi.smul_apply,smul_eq_mul,Matrix.cons_val,Fin.zero_eta,
    Fin.reduceFinMk] <;> ring

def read (m : Col) (u v l : ℝ) (e s : ℝ×ℝ) : PathPair :=
  target m (standard u v) (display m u v l e s)

lemma follows (s : LineZero.Turn m I Q V₀ U B)
    (hc : Central m I Q V₀ U B ν) (fr : Oblique U B x y z σ α 0 γ u v)
    (eq : ∀ i,axis B 0 y i=p*X₀ i+shape δ t i)
    (c : TiltOf M u v D=p/unit δ t) (w : unit δ t≠0) (r : 0<l) :
    let j:=read m u v l D (profile m l σ (unit δ t) γ)
    Matches Q V₀ j.1 j.2 := by
  obtain ⟨b,d,e⟩:=signs (σ * |σ| *unit δ t)
  let S:=reverseY ((origin fr ν).center m U B) b d
  have h : S.vel U=standard u v:=standardV fr m ν d
  have g : S.intercept m U B=display m u v l D (profile m l σ (unit δ t) γ) :=
    standardB hc fr eq c w d e r
  dsimp only [read]
  rw [←h,←g]
  have a : ∃ j : PathPair, Model m (S.vel U) (S.intercept m U B) j.1 j.2 :=
    ⟨(S.posAt Q,S.velAt V₀),S.data s.out,S.final s.toSeparate s.out⟩
  rw [target,dite_eq_left a]
  exact unique_tail s.toSeparate s.out S rfl rfl a.choose_spec

end

end LineFibre
