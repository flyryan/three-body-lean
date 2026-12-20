import FastSlideStill

/-! Differentiating cleared products contributes only a logarithmic derivative of the small parameter. -/
namespace Three.FastSlide
noncomputable section
open Filter Topology Set PoleClock FastMesh FastRow FastTurn
variable {F G R S A B : ℝ → ℝ} {t c a b : ℝ}

theorem power (h : HasDerivAt S (S t * c) t) (n : ℕ) :
    HasDerivAt (fun r => S r ^ n) (S t ^ n * (n*c)) t := by
  induction n with
  | zero => simpa using (hasDerivAt_const t (1:ℝ))
  | succ n ih =>
    simp_rw [pow_succ]
    convert ih.mul h using 1
    push_cast
    ring

theorem scaled {n m : ℕ} (h : HasDerivAt S (S t * c) t) (z : S t ≠ 0)
    (r : Still (fun s => S s ^ n * F s) (fun s => S s ^ m * G s) t)
    (f : HasDerivAt F a t) (g : HasDerivAt G b t) :
    a * G t - F t * b + ((n:ℝ) - m)*c * F t * G t = 0 := by
  obtain ⟨u,v,r₁,r₂,k⟩ := r
  rw [r₁.unique ((power h n).mul f),r₂.unique ((power h m).mul g)] at k
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n z) (pow_ne_zero m z))
  linear_combination k

theorem anchored {p r : ℕ} {H J U V W : ℝ → ℝ}
    (i : Rate F G a t) (j : Rate R S a t) (y : HasDerivAt B b t)
    (u : ∀ᶠ s in 𝓝 t, F s*B s - G s*A s = W s ^ p * H s ∧
      R s*B s - S s*A s = W s ^ p * J s ∧
      G s*B s = W s ^ r * U s ∧ S s*B s = W s ^ r * V s) :
    Still (fun s => W s ^ (p+r) * (H s * V s-J s * U s))
      (fun s => W s ^ (r+r) * (U s * V s)) t := by
  apply replaceBoth (fromAnchor (A:=A) i j y)
  · filter_upwards [u] with s k
    rw [k.1,k.2.1,k.2.2.1,k.2.2.2,pow_add]
    ring
  · filter_upwards [u] with s k
    rw [k.2.2.1,k.2.2.2,pow_add]
    ring

end
end Three.FastSlide
