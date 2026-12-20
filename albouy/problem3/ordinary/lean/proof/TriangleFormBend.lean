import TriangleFormEntries

/-! A putative extra equation would make the two-dimensional kernel totally null for a nondegenerate form. -/
namespace Three.TriangleForm
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Symmetry
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {P : Ideal Phase} {r : Snapshot} {q : Poly ℝ}


def rate (m : Data) (q : Poly ℝ) := m.derivative (C (pos q))

theorem relation (k : Low m h ℓ P) (g : rate m q ∈ P)
    (n : first m (rate m q) ∉ P) {a b : V Phase} (fa : fixed m a) (fb : fixed m b)
    (l : ∀ i, m.impulse a b (m.errL ℓ i) = 0) :
    bend2 (first m (rate m q)) (m.impulse a b (rate m q)) (M₁ m)
      (entry m a b a b) (entry m Xcol 0 a b) ∈ P := by
  have t := curvature k fixed_x fixed_zero fa fb (q:=q) g n
    (fun i => by change first m _ ∈ P;rw [first_L];exact P.zero_mem)
    (fun i => by rw [l];exact P.zero_mem)
  dsimp only at t
  rw [hessian _ _ _ _ fa fb,hessian _ _ _ _ fixed_x fixed_zero,
    hessian _ _ _ _ fa fb,hessian _ _ _ _ fixed_x fixed_zero,
    swap m a b Xcol 0,a11] at t
  exact t

theorem first_mem (k : Low m h ℓ P) (p : HasPoint m P) (g : rate m q ∈ P) :
    first m (rate m q) ∈ P := by
  by_contra n
  have a := relation k g n fixed_zero fixed_y (last_L m ℓ)
  have b := relation k g n fixed_y fixed_x (turn m ℓ)
  have c := relation k g n fixed_y (fixed_add fixed_y fixed_x) (combined m ℓ)
  rw [a22,a12] at a
  rw [a33,a13] at b
  rw [plus,a44,a14] at c
  exact outside p (depends k.prime p n a b c)

end
end Three.TriangleForm
