import CurveAvoid

/-! A prime family of height five has infinitely many real projective plane normals. -/
namespace Three.Curve
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Incidence MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {Q : Ideal CartesianRing} {d : ℕ} {W : Set (V ℝ)}


lemma triangle (w : Case m h S) (g : p∉positionEquations S) :
    ∃ r∈S, area r≠0 ∧ eval r.1.pair p≠0 := by
  by_contra! e
  apply g
  rw [Tilt.proj_eq (m:=m) (fun _ i => (w.shell i).1)]
  change embedQ p∈equationsOf S
  apply SpanSpace.dense w.shell w.prime w.tri
  intro r i a
  rw [applyQ (w.shell i).1,e r i a]

lemma escape (w : Case m h S) (f : W.Finite) (z : ∀ n∈W, n≠0) :
    ∃ r∈S, area r≠0 ∧ ∀ n∈W, n ×₃ area r≠0 := by
  classical
  obtain ⟨g,a,b⟩ := avoid w f.toFinset (fun _ i => z _ (f.mem_toFinset.mp i))
  obtain ⟨r,i,u,v⟩ := triangle w a
  refine ⟨r,i,u,fun n j e => ?_⟩
  obtain ⟨t,k⟩ := tilt_real u (show area r ×₃ n=0 by rw [cross_flip,e,neg_zero])
  apply b r i v n (f.mem_toFinset.mpr j)
  rw [k,area,mul_dot,cross_dot_r,mul_zero]

theorem necessary (w : Case m h S) (b : S ⊆ locus m h F) : many F := by
  intro W y j
  obtain ⟨r,i,t,k⟩ := escape w y j
  exact ⟨area r,t,(b i).2 1,k⟩

end
end Three.Curve
