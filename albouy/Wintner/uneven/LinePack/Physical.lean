module

public import LinePack.Positions

@[expose] public section
noncomputable section
namespace LinePack
open LineGuard Four Tilt Beam Horizon Set Filter Topology
open scoped Matrix Classical
variable {m : Label→ℝ} {q v : ℝ→Row Label ℝ} {u : Row Label ℝ} {I : Set ℝ}
  {x y l G : ℝ}

/-- Four ordinary bodies escaping with four distinct collinear limiting
velocities. At algebraically independent mass ratios eventual coplanarity
forces one fixed orientation for the whole connected time interval. -/
theorem fixed_plane (g : 0<G) (p : ∀ i, 0<m i)
    (op : IsOpen I) (conn : IsPreconnected I) (h : ∀ t ∈ I,Apart (q t))
    (dq : ∀ t∈I,HasDerivAt q (v t) t)
    (dv : ∀ t∈I,∀ i,HasDerivAt (fun r=>v r i)
      (∑ j ∈ Finset.univ.erase i, ((G*m j) / (√((q t j-q t i) ⬝ᵥ (q t j-q t i)))^3)
        • (q t j-q t i)) t)
    (late : ∀ᶠ t in atTop,t∈I) (distinct : Apart u)
    (limit : Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 u))
    (flat : ∀ᶠ t in atTop,∃ n : V ℝ,n ≠ 0 ∧ ∀ i j,(q t i-q t j) ⬝ᵥ n=0)
    (line : ∃ e : V ℝ,e≠0 ∧ ∀ i j,∃ r : ℝ,u i-u j=r • e)
    (ratios : AlgebraicIndependent ℚ ![m 1/m 0,m 2/m 0,m 3/m 0]) :
    ∃ n : V ℝ, n ≠ 0 ∧ ∀ t∈I, ∀ i j, (q t i-q t j) ⬝ᵥ n=0 := by
  have s : Separate (fun i=>G*m i) I q v u :=
    ⟨Four.newton g p op conn h dq dv,late,distinct,limit⟩
  have w : FreeRatios m := by
    have v : ![m 1/m 0,m 2/m 0,m 3/m 0]=(fun i : Fin 3=>m i.succ/m 0) := by
      funext i;fin_cases i <;> rfl
    rwa [v] at ratios
  exact independent s (w.scaled g.ne') line flat

end LinePack
