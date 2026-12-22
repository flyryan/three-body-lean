import CurveExample

/-! Infinitely many real projective zeros of a prime homogeneous ternary form give a smooth real point. -/
namespace Three.Curve
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Incidence MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {Q : Ideal CartesianRing} {d : ℕ} {W : Set (V ℝ)}


def smooth (F : Normals) :=
  ∃ n : V ℝ, n≠0 ∧ eval n F=0 ∧ ∃ i : Fin 3, eval n (pderiv i F)≠0

def changes (F : Normals) :=
  (∃ n : V ℝ, eval n F<0) ∧ (∃ n : V ℝ, 0<eval n F)

lemma canonical (w : Case m h S) (z : Prime F) (b : S ⊆ locus m h F) :
    ideal S=Ideal.span {F} := by
  obtain ⟨G,g⟩ := w.generator
  exact g.2.2.trans (Ideal.span_singleton_eq_span_singleton.mpr (w.unique g z (fun _ j => (b j).2 1)))

lemma partial_zero (z : Prime F) (i : Fin 3) (v : F∣pderiv i F) : pderiv i F=0 := by
  by_contra e
  have y := deg_pderiv i F
  have b := totalDegree_le_of_dvd_of_isDomain v e
  have u : F.totalDegree=0 := by omega
  exact z.not_isUnit (unit z.ne_zero u)

lemma smooth_of_case (w : Case m h S) (z : Prime F) (b : S ⊆ locus m h F) : smooth F := by
  by_contra y
  have n (i : Fin 3) : pderiv i F=0 := by
    apply partial_zero z i
    rw [←Ideal.mem_span_singleton,←canonical w z b]
    change atArea (pderiv i F)∈positionEquations S
    by_contra d
    obtain ⟨r,k,u,v⟩ := triangle w d
    rw [Triple.pair,eval_area] at v
    exact y ⟨area r,u,(b k).2 1,i,v⟩
  have q := Directions.constant n
  exact z.not_isUnit (unit z.ne_zero (totalDegree_eq_zero_iff_eq_C.mpr q))

theorem smooth_of_many (a : F.IsHomogeneous d) (z : Prime F)
    (i : many F) : smooth F :=
  smooth_of_case (converse a z.ne_zero (prime ⟨1,1,1,1,one_pos,one_pos,one_pos,one_pos⟩ 0 a z i).1) z (Set.Subset.refl _)

end
end Three.Curve
