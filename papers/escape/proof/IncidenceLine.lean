import IncidenceFold

/-! All collinear position pairs satisfy the identities of a prime position ideal of height at most one invariant under column changes. -/
namespace Three.Incidence
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}


open MvPolynomial Symmetry

lemma fold_mem (u : Restriction.All (positionEquations S)) (a b : ℝ)
    (f : R) (k : f∈positionEquations S) : fold a b f∈positionEquations S := by
  intro r i
  rw [Triple.pair,evaluated]
  simpa only [zero_smul,add_zero] using
    u.closed (x:=r.1.b-r.1.a) (y:=r.1.c-r.1.b) (fun _ j => j r i) a 0 b 0 f k

theorem lines (p : (positionEquations S).IsPrime) (t : (positionEquations S).height≤1)
    (u : Restriction.All (positionEquations S)) (e : S.Nonempty)
    (z : V ℝ) (a b : ℝ) (f : R) (k : f∈positionEquations S) :
    eval (pack (a • z) (b • z)) f=0 := by
  obtain ⟨r,j⟩ := e
  by_contra g
  have n : fold a b f≠0 := by
    intro w
    apply g
    rw [←evaluated a b z 0 f,w,map_zero]
  have w := Tilt.forced p t (rule z) (core_fixed (rule z) (folded a b z f) (fold_mem u a b f k)) n
  have o := through_origin (x₀:=r.1.b-r.1.a) (y₀:=r.1.c-r.1.b) u (fun _ v => v r j)
  have y := through_axis z w o
  apply g
  simpa only [zero_smul,zero_add] using u.closed y 0 a 0 b f k

end
end Three.Incidence
