module

public import EqualStep.Mirror
public import EqualStep.Forced

@[expose] public section
noncomputable section
namespace EqualStep
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {f g h q v : ℝ → ℝ} {u w a c d b : ℝ} {n i k : ℕ} {s p r : ps}
variable {ν t : ℝ}

open Tilt Four Strait Beam
variable {m : Label→ℝ} {o i j : Label} {x y z : V ℝ}
  {q v : ℝ→Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {α β γ σ ρ δ c r t p : ℝ}

variable {s A ℓ a : ℝ} {P L N : Label→ps} {J : Label→Label→ps}


theorem Tilted.matches (fr : Tilted u b x y z σ α β γ) (e : Offset (axis b 0 y) c p 1 1) :
    Echoes b := by
  apply offset_pair fr.orthogonal
  · rw [fr.fore,fr.fore,fr.fore,e.eqn,e.eqn,e.eqn]
    norm_num [shape,idx]
    ring
  · rw [e.eqn,e.eqn,e.eqn]
    norm_num [shape,idx]
    ring
  · rw [fr.along]
    simp only [Pi.smul_apply,smul_eq_mul,fr.coord]
    norm_num [idx]
    ring

lemma matching (h : ∀ i, m i=A*weights 1 i) : ∀ i,m (flip i)=m i := by
  intro i
  rw [h,h]
  fin_cases i <;> norm_num [weights,flip,Fin.revPerm,Fin.rev]

theorem Central.offsets (hc : Central m I q v u b ν) (d : Spaced u)
    (flat : ∀ᶠ t in atTop, leanOn (q t)) (np : ¬Plane I q) :
    (∀ i,m (flip i)=m i) ∧ Echoes b := by
  obtain ⟨x,y,z,σ,α,β,γ,fr⟩:=hc.tilted d flat np
  obtain ⟨c,p,δ,t,e⟩:=fr.basis
  have w:=fr.toStep.law hc
  obtain ⟨J,P,L,N,script⟩:=fr.script hc flat w e
  have g:=div_ne_zero fr.ne e.nz
  have k:=div_ne_zero (mul_ne_zero g w.left.ne') (pow_ne_zero 3 (abs_ne_zero.mpr fr.ne))
  obtain ⟨j,rfl,rfl⟩:=Pack.forced w.right k e.form script
  exact ⟨matching (by simpa only [j] using w.masses),fr.matches e⟩

theorem central_symmetry (p : Separate m I q v u) (d : Spaced u)
    (flat : ∀ᶠ t in atTop, leanOn (q t)) (np : ¬Plane I q)
    (a : ¬Beam.Independent m u) :
    (∀ i,m (flip i)=m i) ∧ ∀ t∈I, Echoes (q t) ∧ Echoes (v t) := by
  obtain ⟨ν,b,hc⟩:=d.central p a
  obtain ⟨y,l⟩:=hc.offsets d flat np
  have h:=p.symmetric hc.intercept 0 y d.echoes.link l.link
  exact ⟨y,fun t ht=>⟨echoes_of_link (h t ht).1,echoes_of_link (h t ht).2⟩⟩

end EqualStep
