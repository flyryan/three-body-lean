import CurveRegular

/-! A smooth real zero forces both signs. -/
namespace Three.Curve
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Incidence MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {Q : Ideal CartesianRing} {d : ℕ} {W : Set (V ℝ)}


lemma derivative (F : Normals) (n : V ℝ) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => eval (n+t • Three.unit i) F) (eval n (pderiv i F)) 0 := by
  induction F using MvPolynomial.induction_on with
  | C r => simp only [eval_C,pderiv_C,map_zero];exact hasDerivAt_const _ _
  | add f g a b => simp only [map_add];exact a.add b
  | mul_X f j k =>
    have u : HasDerivAt (fun t : ℝ => eval (n+t • Three.unit i) (X j))
        (eval n (pderiv i (X j))) 0 := by
      by_cases e : j=i
      · subst j
        simpa [Three.unit,add_comm] using ((hasDerivAt_id' (0:ℝ)).const_add (n i))
      simpa [Three.unit,pderiv_X_of_ne e,Ne.symm e] using (hasDerivAt_const (0:ℝ) (n j))
    have a := k.mul u
    simp only [zero_smul,add_zero] at a
    simp only [pderiv_mul,map_add,map_mul]
    exact a

theorem changes_of_smooth (v : smooth F) : changes F := by
  obtain ⟨n,_,a,i,b⟩ := v
  have k := derivative F n i
  let q := fun t : ℝ => eval (n+t • Three.unit i) F
  have e : q 0=0 := by rw [show q 0=eval n F by simp [q],a]
  constructor
  · by_contra! y
    have j : IsLocalMin q 0 := Filter.Eventually.of_forall fun t => by
      change q 0≤q t
      rw [e]
      exact y _
    exact b (j.hasDerivAt_eq_zero k)
  by_contra! y
  have j : IsLocalMax q 0 := Filter.Eventually.of_forall fun t => by
    change q t≤q 0
    rw [e]
    exact y _
  exact b (j.hasDerivAt_eq_zero k)

end
end Three.Curve
