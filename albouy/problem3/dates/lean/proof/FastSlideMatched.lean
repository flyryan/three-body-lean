import FastSlideStep

/-! The power correction at positive inverse distance using only a cleared identity. -/
namespace Three.FastSlide
noncomputable section
open Filter Topology Set PoleClock FastMesh FastRow FastTurn
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {O U : Set E} {J : Set ℝ} {M : Submodule ℝ (ℝ → ℝ)}
variable {f g : ℝ × E → ℝ → ℝ} {x : E} {t : ℝ}
variable {A : PoleClock.Field E} {c u a d : ℝ} {z : ℝ × E}

def Match (f g h k : ℝ × E → ℝ → ℝ) (a : ℝ) (p r : ℕ) (z : ℝ × E) (J : Set ℝ) :=
  ∀ t ∈ J, f z t*g z a - g z t*f z a = z.1^p * h z t ∧
    g z t*g z a = z.1^r * k z t

variable {h k : ℝ × E → ℝ → ℝ} {p r : ℕ}

theorem matched (e : ∀ᶠ w in 𝓝 z, Match f g h k a p r w J)
    (o : IsOpen J) (i : t ∈ J) (j : u ∈ J) (v : Drifts A c d z J f g)
    (b : DifferentiableAt ℝ (fun w => g w a) z) :
    Still (fun s => (step A c z s).1^(p+r) * num h k (course A c z t u s))
      (fun s => (step A c z s).1^(r+r) * den k (course A c z t u s)) 0 := by
  have der := step_zero A c z
  rw [← start A c z] at b
  have w := b.hasFDerivAt.comp_hasDerivAt 0 der
  have y : Tendsto (step A c z) (𝓝 0) (𝓝 z) := by
    simpa only [start] using der.continuousAt.tendsto
  have g₁ : Tendsto (fun r => t+r) (𝓝 (0:ℝ)) (𝓝 t) := by
    simpa using (show Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0) from tendsto_id).const_add t
  have g₂ : Tendsto (fun r => u+r) (𝓝 (0:ℝ)) (𝓝 u) := by
    simpa using (show Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0) from tendsto_id).const_add u
  refine anchored (A:=fun s => f (step A c z s) a)
    (H:=fun s => h (step A c z s) (t+s)) (J:=fun s => h (step A c z s) (u+s))
    (U:=fun s => k (step A c z s) (t+s)) (V:=fun s => k (step A c z s) (u+s))
    (W:=fun s => (step A c z s).1) (p:=p) (r:=r) (v t i) (v u j) w ?_
  filter_upwards [y.eventually e,g₁.eventually (o.eventually_mem i),
    g₂.eventually (o.eventually_mem j)] with s l m n
  exact ⟨(l _ m).1,(l _ n).1,(l _ m).2,(l _ n).2⟩

theorem correction (e : ∀ᶠ w in 𝓝 z, Match f g h k a p r w J)
    (o : IsOpen J) (i : t ∈ J) (j : u ∈ J) (v : Drifts A c d z J f g)
    (b : DifferentiableAt ℝ (fun w => g w a) z)
    (w : DifferentiableAt ℝ (num h k) (z,t,u))
    (y : DifferentiableAt ℝ (den k) (z,t,u)) (l : z.1 ≠ 0) :
    FastTurn.bracket (num h k) (den k) (z,t,u) (carry A c z) +
      ((↑(p+r) : ℝ) - ↑(r+r)) * logRate A c z * num h k (z,t,u) * den k (z,t,u) = 0 := by
  have j' : (step A c z 0).1 ≠ 0 := by rwa [start]
  have s := scaled (first_move A c z) j' (matched e o i j v b)
    (move (A:=A) (c:=c) w) (move (A:=A) (c:=c) y)
  rw [course_zero] at s
  exact s

end
end Three.FastSlide
