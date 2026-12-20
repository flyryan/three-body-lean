import StretchBound

/-! Exact alternatives for the algebraic freedom of velocities on a single ordinary arc with zero angular momentum. -/
namespace Three.RealPhase.Data.Trace
noncomputable section
open Restriction Ruler Stretch Axial
variable {m : Data} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}
  (c : m.CartesianMotion I p v) (j : s∈I)
include c j


open MvPolynomial

theorem arc_table (l : m.angular (p s) (v s)=0) :
    let A := arc I p v
    let T := hull m (p s,v s)
    let k := (cartEquations A).height
    let d := (positionEquations A).height
    onePlane A ∧ 2≤d ∧ d≤5 ∧ k≤11 ∧
    ((k=6 ∧ d=2) ∨
      (k=9 ∧ d=4 ∧ oneFreeRate A ∧
        ∃ t w, FixedAxes m T t w ∧ FixedAxes m A t w ∧
          ∀ q : Point, (∀ f∈positionEquations A, eval q f=0) ↔ ∃ a b, q=spanOf t w a b) ∨
      (k=d+6 ∧ algebraicRates A ∧ finiteRates A ∧ finiteRates T)) := by
  dsimp only
  have y := (arc_zero c j l).1
  have q := arc_prime c j
  have z := at_level c j
  have p₀ := Tilt.pos_prime z q
  have d := Stretch.bound (valid c) (stable c) p₀ q ⟨_,holds j⟩
  refine ⟨y,Tilt.rank z q y,d.1,d.2,?_⟩
  by_cases n : algebraicRates (arc I p v)
  · have h := (rates_iff q).mpr n
    refine Or.inr (Or.inr ⟨h,n,rates_finite z q n,?_⟩)
    have k := z (holds j)
    rw [(same_equations c j).1,(same_equations c j).2] at h
    exact rates_finite (level k) (cart_prime k) ((rates_iff (cart_prime k)).mp h)
  rcases free_axes c j l n with ⟨k,u,_⟩|⟨k,u,f,t,w,a,b⟩
  · exact Or.inl ⟨k,u⟩
  exact Or.inr (Or.inl ⟨k,u,f,t,w,a,b,b.exact⟩)

theorem middle_axes (l : m.angular (p s) (v s)=0)
    (h : (cartEquations (arc I p v)).height=(positionEquations (arc I p v)).height+5) :
    let A := arc I p v
    (cartEquations A).height=9 ∧ (positionEquations A).height=4 ∧
    ∃ t w, FixedAxes m A t w := by
  obtain ⟨i,z⟩ := (middle_case (at_level c j) (arc_prime c j) h).1
  rcases free_axes c j l (fun g => z (g i)) with ⟨k,d,_⟩|⟨k,d,_,t,w,_,b⟩
  · rw [k,d] at h;norm_num at h
  exact ⟨k,d,t,w,b⟩

end
end Three.RealPhase.Data.Trace
