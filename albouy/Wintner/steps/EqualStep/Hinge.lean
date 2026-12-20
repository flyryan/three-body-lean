module

public import EqualStep.Fork
public import EqualStep.Vertical

@[expose] public section
namespace EqualStep.Pack
open Finset

open Four
local notation "ps" => PowerSeries ℝ
variable {s : Site} {X : List ℝ} {d : Data}
  {r a β δ t p w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}

/-- The first exact restriction on an asymmetric central progression.
The transverse profile must have a nonzero first curvature, and only three
possible longitudinal shears remain. -/
theorem alternatives (h : Signature r) (u : 0<r) (v : r≠1) :
    ∃ a β t p w J P L N, a≠0 ∧ 0<w ∧ Script r a β 1 t p w J P L N ∧
      ((β=0 ∧ cutP t r≠0 ∧ 84*p*cutP t r= -cutJ t r) ∨
       ((β=1/2 ∨ β= -1/2) ∧ cutP t r=0)) := by
  obtain ⟨a,β,δ,t,p,w,b,k,z,J,P,L,N,y⟩:=h
  rcases k with e|⟨e,f⟩
  · subst δ
    exact ⟨a,β,t,p,w,J,P,L,N,b,z,y,choose y b u (fun f=>v f.1)⟩
  subst δ t
  exact False.elim (Vertical.excluded y b u)

theorem necessary {m : Label→ℝ} {I : Set ℝ} {q v : ℝ→Row Label ℝ}
    {u b : Row Label ℝ} {ν : ℝ} (hc : Central m I q v u b ν) (d : Spaced u)
    (flat : ∀ᶠ t in Filter.atTop, Beam.leanOn (q t)) (np : ¬Plane I q) (e : m 0≠m 3) :
    ∃ σ A r, MassLaw m ν σ A r ∧ r≠1 ∧
      ∃ a β t p w J P L N, a≠0 ∧ 0<w ∧ Script r a β 1 t p w J P L N ∧
        ((β=0 ∧ cutP t r≠0 ∧ 84*p*cutP t r= -cutJ t r) ∨
         ((β=1/2 ∨ β= -1/2) ∧ cutP t r=0)) := by
  obtain ⟨σ,A,r,f,y⟩ := hc.reduction d flat np
  have v := mt f.equal.mp e
  exact ⟨σ,A,r,f,v,alternatives y f.right v⟩

end EqualStep.Pack
