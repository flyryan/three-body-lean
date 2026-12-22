import StretchFrame

/-! A single zero-angular-momentum motion with algebraically free velocities has either the ordinary planar count or exactly two free position parameters on fixed axes. -/
namespace Three.RealPhase.Data.Trace
noncomputable section
open Restriction Ruler Stretch Axial
variable {m : Data} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}
  (c : m.CartesianMotion I p v) (j : s∈I)
include c j


lemma nine (l : m.angular (p s) (v s)=0)
    (n : ¬algebraicRates (arc I p v)) (d : (positionEquations (arc I p v)).height=4) :
    (cartEquations (arc I p v)).height=9 := by
  have u := rateLimit (at_level c j) (arc_prime c j) n
  rw [d,show (4:ℕ∞)+5=9 by norm_num] at u
  refine le_antisymm u ?_
  by_contra! a
  rw [show (9:ℕ∞)=8+1 by norm_num] at a
  have b := (ENat.lt_add_one_iff (by simp : (8:ℕ∞)≠⊤)).mp a
  have e := counts c j l b
  dsimp only at e
  rw [d] at e
  norm_num at e

lemma free_hull (n : ¬algebraicRates (arc I p v)) :
    ¬algebraicRates (hull m (p s,v s)) := by
  rw [←rates_iff (cart_prime (at_level c j (holds j))),←(same_equations c j).1,
    ←(same_equations c j).2,rates_iff (arc_prime c j)]
  exact n

lemma framed (l : m.angular (p s) (v s)=0)
    (n : ¬algebraicRates (arc I p v)) (k : (cartEquations (arc I p v)).height≠6) :
    ∃ t w, FixedAxes m (hull m (p s,v s)) t w := by
  let T := hull m (p s,v s)
  have v₀ : (p s,v s)∈m.shell (m.energy (p s) (v s)) 0 := ⟨valid c _ (holds j),rfl,l⟩
  have r := (hull_zero v₀).resolve_left (by rwa [←(same_equations c j).1])
  have e := level v₀
  have a := cart_prime v₀
  have u := persistent m (p s,v s)
  have g := free_hull c j n
  have b : Straight T ∨ m.isosceles T := by
    rcases (free_complete e a (closed v₀) g).mp u with f|⟨f,_⟩|⟨f,_⟩|y
    · rw [f,(m.shell_real _ _).2.2.2.2] at r
      norm_num at r
    · rw [f] at r;norm_num at r
    · rw [f] at r;norm_num at r
    exact y.1
  obtain ⟨t,y,z⟩ := available e a u b
  obtain ⟨w,o,d,q,mv,x,h⟩ := sample_both c j y (y.scales e a u g)
  exact ⟨t,w,o,z.imp (fun f => ⟨f,x f⟩) (fun f => ⟨f,h f⟩),d,mv,q⟩

end
end Three.RealPhase.Data.Trace
