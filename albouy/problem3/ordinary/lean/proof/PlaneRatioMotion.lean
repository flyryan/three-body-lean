import PlaneRatioConstant

/-! Recover the bracket identity from local constancy on every ordinary motion. -/
namespace Three.PlaneRatio
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame PlaneGap PlaneRead Filter Topology MvPolynomial
variable {m : Data} {h : ℝ} {ℓ n : V ℝ} {A : Axes n} {w x y : Coord} {r : Snapshot} {S : Set Snapshot} {f g : Phase}


def along (m : Data) (h : ℝ) (ℓ n : V ℝ) (g f : Phase) :=
  ∀ ⦃I Q W⦄, m.CartesianMotion I Q W → ∀ ⦃s⦄, s ∈ I → (Q s,W s) ∈ slice m h ℓ n →
    observe (relative (Q s,W s)) g ≠ 0 →
    ∀ᶠ t in 𝓝 s, t ∈ I → observe (relative (Q t,W t)) g ≠ 0 →
      observe (relative (Q t,W t)) f / observe (relative (Q t,W t)) g =
      observe (relative (Q s,W s)) f / observe (relative (Q s,W s)) g

theorem derive (a : along m h ℓ n g f) (u : r ∈ slice m h ℓ n)
    (w : observe (relative r) g ≠ 0) : observe (relative r) (LevelRatio.bracket m g f) = 0 := by
  obtain ⟨I,Q,W,y,b,c,t⟩ := m.local_existence u.1.1
  let x := fun s => relative (Q s,W s)
  have e : (Q 0,W 0) = r := Prod.ext b c
  have j : observe (x 0) g ≠ 0 := by rw [show x 0 = relative r from congrArg relative e];exact w
  have z := a t y (e.symm ▸ u) j
  have p : HasDerivAt (fun s => observe (x s) f) (observe (x 0) (m.derivative f)) 0 :=
    t.project.chain y f
  have q : HasDerivAt (fun s => observe (x s) g) (observe (x 0) (m.derivative g)) 0 :=
    t.project.chain y g
  have v : (fun s => observe (x s) f / observe (x s) g) =ᶠ[𝓝 0]
      (fun _ => observe (x 0) f / observe (x 0) g) := by
    filter_upwards [z,t.op.mem_nhds y,q.continuousAt.eventually_ne j] with s l i k
    exact l i k
  have d := (p.div q j).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq v)
  have C := (div_eq_zero_iff.mp d).resolve_right (pow_ne_zero _ j)
  rw [←e,LevelRatio.bracket,map_sub,map_mul,map_mul,mul_comm,mul_comm (observe _ (m.derivative g))]
  exact C

theorem identity (l : compatible n ℓ) (v : g ∉ equationsOf (slice m h ℓ n))
    (a : along m h ℓ n g f) :
    LevelRatio.bracket m g f ∈ equationsOf (slice m h ℓ n) := by
  have k : g * LevelRatio.bracket m g f ∈ equationsOf (slice m h ℓ n) := by
    rintro _ ⟨r,u,rfl⟩
    rw [map_mul]
    by_cases y : observe (relative r) g = 0
    · rw [y,zero_mul]
    rw [derive a u y,mul_zero]
  exact ((PlaneGap.properties m h l).2.2.2.2.1.mem_or_mem k).resolve_left v

end
end Three.PlaneRatio
