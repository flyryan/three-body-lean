module

public import VelocityTriangle.Solution

@[expose] public section
noncomputable section
namespace VelocityTriangle
open Set Filter Topology Outbound ParabolicEscape
open scoped NNReal ContDiff Matrix
open Metric
variable {K a b c s t : ℝ} {x y D U A B C Y W L : Chart} {F : Chart → Chart}
  {h:ℝ→Chart} {G:ℝ→Chart→Chart}

variable {u w:ℝ}
def triangle (u w:ℝ) : Chart := ![0,0,u,w,0]
lemma smooth_along (w:0<U 3) {d:Chart→ℝ} (e:ContDiffAt ℝ 2 d U) :
    ContDiffAt ℝ 2 (fun x=>along (d x) x) U := by
  have q:0<(d U)^2+U 3^2+U 4^2 := by
    positivity
  have g : ContDiffAt ℝ 2 (fun x=>(d x)^2+x 3^2+x 4^2) U := by fun_prop
  exact ((g.sqrt q.ne').pow 3).inv (pow_ne_zero _ (Real.sqrt_ne_zero'.mpr q))

lemma smooth (a b c:ℝ) (r₀:0<U 3) : ContDiffAt ℝ 2 (regular a b c) U := by
  have p: ContDiffAt ℝ 2 near U := by unfold near;fun_prop
  have q: ContDiffAt ℝ 2 far U := by unfold far;fun_prop
  have l: ContDiffAt ℝ 2 left U := p.mul (smooth_along r₀ p)
  have r: ContDiffAt ℝ 2 right U := q.mul (smooth_along r₀ q)
  have w: ContDiffAt ℝ 2 (down a b c) U :=
    ((contDiffAt_const.mul (smooth_along r₀ p)).add (contDiffAt_const.mul (smooth_along r₀ q))).add
      (contDiffAt_const.mul (smooth_along r₀ contDiffAt_const))
  rw [contDiffAt_pi]
  intro i
  fin_cases i <;> simp [regular] <;> fun_prop


lemma launch (p:0<a) (q:0<b) (c u:ℝ) (z:0<w) :
    Profile (coefficient a b) (pairForce a b) (triangle u w) (split a b (coefficient a b))
      offset (regular a b c) := by
  have i:=coeff_pos p q
  have k:=coeff_cube p q
  exact ⟨i,by rw [line_norm p q,k],rfl,rfl,rfl,
    by simp [regular,triangle,left,right,near,far],lead p q i k,
    fun _ g v=>regular_scale a b c g v,smooth a b c z⟩

theorem half_turn (p:0<a) (q:0<b) (c u:ℝ) (z:0<w) :
    ∃ x v, Tail (coefficient a b) (pairForce a b) (triangle u w) (regular a b c) x v := by
  exact (launch p q c u z).solution rfl rfl (by simp [regular,triangle]) rfl

end VelocityTriangle
