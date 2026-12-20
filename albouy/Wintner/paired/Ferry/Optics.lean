module

public import Ferry.Exact

@[expose] public section
noncomputable section
namespace Ferry
open Set Filter Topology Four Tilt Harbor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
lemma units (e : X ⨯₃ Y≠0)
    (k : lineRule X (a • A) (a^2 • B) Y (a • C) (a^2 • F) Z U W) (h c : ℝ) :
    let D:=remnant X A Y C Z U a
    h • (c • (Z ⨯₃ U)) = (c*a) • (Z ⨯₃ fit X Y Z (h • (A-X)) (h • (C-Y)))
      - D ⨯₃ rem X (h • (A-X)) (h • B) Y (h • (C-Y)) (h • F)
        Z D (h • (W-(-c) • Z)) a := by
  rw [raw (c:=c) e k]
  simp only [rem,fit_scale,map_sub,map_smul]
  ext i
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

lemma lim_remnant {l : Filter ℝ} (hx : Tendsto x l (𝓝 X)) (hy : Tendsto y l (𝓝 Y))
    (nz : X ⨯₃ Y≠0) (o : (X ⨯₃ Y) ⬝ᵥ Z = 0)
    (hq : Tendsto f l (𝓝 X)) (hv : Tendsto g l (𝓝 Y))
    (hz : Tendsto z l (𝓝 Z)) (hw : Tendsto w l (𝓝 U)) (hd : Tendsto r l (𝓝 a)) :
    Tendsto (fun t=>remnant (x t) (f t) (y t) (g t) (z t) (w t) (r t)) l (𝓝 (U-a • Z)) := by
  have k:=hw.sub (hd.smul (limit_fit hx hy nz hz hq hv))
  rw [project nz o] at k
  exact k

lemma lim_rem {l : Filter ℝ} {e : ℝ→V ℝ} (hx : Tendsto x l (𝓝 X))
    (hy : Tendsto y l (𝓝 Y)) (nz : X ⨯₃ Y≠0) (hz : Tendsto z l (𝓝 Z))
    (ha : Tendsto x₁ l (𝓝 A)) (hc : Tendsto a₁ l (𝓝 C))
    (hb : Tendsto x₂ l (𝓝 0)) (hf : Tendsto a₂ l (𝓝 0))
    (hw : Tendsto w l (𝓝 U)) (hd : Tendsto r l (𝓝 a)) (he : Tendsto e l (𝓝 0)) :
    Tendsto (fun t=>rem (x t) (x₁ t) (x₂ t) (y t) (a₁ t) (a₂ t)
      (z t) (w t) (e t) (r t)) l (𝓝 (-((3*a) • fit X Y U A C))) := by
  have j:=(he.sub ((hd.pow 2).smul (limit_fit hx hy nz hz hb hf))).sub
    ((hd.const_mul 3).smul (limit_fit hx hy nz hw ha hc))
  rw [show fit X Y Z 0 0=0 by simp [fit],smul_zero,zero_sub,neg_zero,zero_sub] at j
  exact j

end Ferry
