import PoleEquationsSelf

/-! The transverse primitive forces the two rows. The longitudinal primitive cannot exist. -/
namespace Three.PoleEquations
noncomputable section
open Filter Topology RealPole PoleTerm PoleRule PolePair PoleEdge PoleTriangle
variable {a b c d h ℓ s t u v w x y p q r A B : ℝ} {f g : ℝ → ℝ} {k l j : ℝ}

theorem rows (e : PoleTriangle.Clock a b c x y) (hk : k≠0)
    (z : OpenTest.primitive f)
    (h : ∀ᶠ t in atTop, f t=k*(normal a b c x y A B p q t+selfPart a b c u v w 4 t)) :
    StraightRows.Rows A B x y p q := by
  have l:=read_zero z hk (PoleTriangle.two e A B p q) (no_self a b c u v w b (.inr rfl)) h
  have r:=read_zero z hk (PoleTriangle.one e A B p q) (no_self a b c u v w a (.inr rfl)) h
  have nz:=pow_ne_zero 3 e.nz
  exact ⟨(div_eq_zero_iff.mp l).resolve_right nz,
    neg_eq_zero.mp ((div_eq_zero_iff.mp r).resolve_right nz)⟩

theorem impossible (e : PoleTriangle.Clock a b c x y) (hk : k≠0)
    (A0 : 0<A) (B0 : 0<B) (z : OpenTest.primitive f)
    (h : ∀ᶠ t in atTop, f t=k*(PoleTriangle.along a b c x y A B t+selfPart a b c u v w 3 t)) :
    False := by
  have l:=read_zero z hk (PoleTriangle.along_one e A B) (no_self a b c u v w a (.inl rfl)) h
  have i:=e.left
  have j:=e.right
  have d:=e.nz
  exact (show 0<(A*y+B*x)/((x+y)*y*(shift3 a b x y)^2) by positivity).ne' l

end
end Three.PoleEquations
