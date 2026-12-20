import FastRowBasic

/-! Strip common powers without leaving the same finite span. -/
namespace Three.FastRow
noncomputable section
open Filter Topology Set PoleClock
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {O U : Set E} {J : Set ℝ} {M : Submodule ℝ (ℝ → ℝ)}
variable {f g : ℝ × E → ℝ → ℝ} {x : E} {t : ℝ}

def Stripped (U : Set E) (J : Set ℝ) (n : ℕ) (f g : ℝ × E → ℝ → ℝ) :=
  ∀ x ∈ U, ∀ᶠ z in 𝓝 ((0:ℝ),x), ∀ t ∈ J, f z t = z.1^n * g z t

def Tail (O : Set E) (f g : ℝ × E → ℝ → ℝ) :=
  ∀ x ∈ O, ∀ᶠ z in 𝓝 ((0:ℝ),x), ∀ t, f z t = f (0,z.2) t + z.1 * g z t

theorem Row.tail (a : Row O M f) : ∃ g, Row O M g ∧ Tail O f g := by
  induction a with
  | @pure u v s r =>
    obtain ⟨b,p,k⟩ := s.tail
    refine ⟨_,Row.pure p r,fun x i => ?_⟩
    filter_upwards [k x i] with z a t
    rw [a]
    ring
  | add _ _ l r =>
    obtain ⟨h,t,k⟩ := l
    obtain ⟨g,s,p⟩ := r
    refine ⟨_,t.add s,fun x i => ?_⟩
    filter_upwards [k x i,p x i] with z a b t
    rw [a t,b t]
    ring

omit [NormedSpace ℝ E] in
theorem Tail.more {k : ℕ} {w : ℝ × E → ℝ → ℝ} (a : Tail O f g)
    (o : IsOpen U) (q : U ⊆ O) (b : ∀ y ∈ U, ∀ u ∈ J, f (0,y) u = 0)
    (i : Stripped U J k g w) : Stripped U J (k+1) f w := by
  intro y u
  filter_upwards [a y (q u),i y u, continuousAt_snd.eventually (o.eventually_mem u)] with z p t e r m
  rw [p r,t r m,b _ e r m]
  ring

omit [NormedSpace ℝ E] in
theorem Stripped.refl (U : Set E) (J : Set ℝ) (f : ℝ × E → ℝ → ℝ) :
    Stripped U J 0 f f :=
  fun _ _ => Eventually.of_forall (fun _ _ _ => by simp)

end
end Three.FastRow
