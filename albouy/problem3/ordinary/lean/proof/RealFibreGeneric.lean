import RealFibreMany

/-! Infinite velocity choices occur off every prescribed proper position hypersurface. -/
namespace Three.RealFibre
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction Filter Topology
variable {m : Data} {h a b : ℝ} {ℓ : V ℝ} {w : Point} {r : Snapshot} {S : Set Snapshot}


open MvPolynomial

theorem on_open (f : R) (z : Point) (U : Set Point) (b : U∈𝓝 z)
    (a : ∀ w∈U, eval w f=0) : f=0 := by
  obtain ⟨ε,e,t⟩ := Metric.mem_nhds_iff.mp b
  apply MvPolynomial.funext_set (fun i => Set.Ioo (z i-ε) (z i+ε))
    (fun i => Set.Ioo_infinite (by linarith))
  intro u g
  rw [map_zero]
  apply a u
  apply t
  rw [Metric.mem_ball,dist_pi_lt_iff e]
  intro i
  obtain ⟨l,k⟩ := g i (Set.mem_univ _)
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith,by linarith⟩

theorem off (m : Data) (h : ℝ) (ℓ : V ℝ) (f : R) (n : f ≠ 0) :
    ∃ q : Triple, eval q.pair f ≠ 0 ∧ Set.Infinite (above (m.shell h ℓ) q) := by
  by_contra! e
  obtain ⟨w,g⟩ := exists_room m h ℓ
  apply n
  apply on_open f w _ ((open_room m h ℓ).mem_nhds g)
  intro u a
  by_contra t
  exact infinite a (e (m.body u) (by rw [m.body_pair]; exact t))

theorem no_finite (s : m.shell h ℓ ⊆ S) : ¬finiteRates S := by
  rintro ⟨f,p,r⟩
  obtain ⟨q,n,a⟩ := off m h ℓ f (fun e => p (e.symm ▸ (positionEquations S).zero_mem))
  exact a ((r q n).subset (fun _ g => s g))

end
end Three.RealFibre
