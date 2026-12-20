import ScaleFieldLevel

/-! For every separated placement, one nonzero polynomial in velocities per degree. -/
namespace Three.ScaleField
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open ScaleRay Sampled ImpulseBridge
variable {m : Data} {q v : Point} {n : ℕ} {c : Fin n → ℝ}

def Determines (m : Data) (q v : Point) (c : Fin n → ℝ) (f : Sampled.Poly n) : Prop :=
  holds m c f (m.restore (q,v)) → Clocks.allValues (shellAt m (q,v)) f

def arc (m : Data) (q v : Point) (c : Fin n → ℝ) (f : Sampled.Poly n) : Prop :=
  ∀ {I : Set ℝ} {Q V : ℝ → Triple} {s t : ℝ}, m.CartesianMotion I Q V →
    s ∈ I → (Q s).pair = q → (V s).pair = v → t ∈ times I s c →
    (∀ᶠ u in 𝓝 t, watch Q V s c u f = 0) →
    Clocks.allValues (shellAt m (q,v)) f

theorem motion {f : Sampled.Poly n} (h : Determines m q v c f) : arc m q v c f := by
  intro I Q V s t u a b g k e
  have j := from_germ u a k e
  apply h
  unfold restore
  rw [←b,←g,m.centered_body (u.center s a),m.centered_body (u.velocity s a)]
  exact j

theorem generic_degree (h : LargeRows m q) (hq : Apart q) (a : ∀ i, 0 < c i)
    (o : StrictMono c) (k : ℕ) :
    ∀ᶠ v in RealPhase.generic, ∀ f : Sampled.Poly n, f.totalDegree ≤ k →
      Determines m q v c f := by
  classical
  let U := MvPolynomial.restrictTotalDegree (Sampled.Var n) ℝ k
  let b := Module.finBasis ℝ U
  filter_upwards [list h hq a o (fun i => (b i).val)] with v l
  intro f d
  let F : U := ⟨f,(MvPolynomial.mem_restrictTotalDegree _ k f).mpr d⟩
  have e : linear (fun i => (b i).val) (fun i => b.repr F i) = f := by
    have t := congrArg U.subtype (b.sum_repr F)
    simp only [map_sum,map_smul,Submodule.subtype_apply,MvPolynomial.smul_eq_C_mul] at t
    exact t
  rw [←e]
  exact l _

theorem degree (h : LargeRows m q) (hq : Apart q) (a : ∀ i, 0 < c i)
    (o : StrictMono c) (k : ℕ) :
    ImpulseSieve.Abundant fun v => ∀ f : Sampled.Poly n, f.totalDegree ≤ k →
      arc m q v c f :=
  ImpulseSieve.available ((generic_degree h hq a o k).mono
    (fun _ u f d => motion (u f d)))

end
end Three.ScaleField
