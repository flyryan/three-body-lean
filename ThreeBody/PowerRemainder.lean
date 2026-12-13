module

public import ThreeBody.PowerTrack

/-! # Comparing expressions to second order in a positive small parameter -/
@[expose] public section
noncomputable section
open Filter Real
open scoped Topology

namespace ThreeBody.Release.Power

/-- The two functions differ by o(e²). Only the values along the given
filter matter. No differentiability with respect to e is assumed. -/
def Matches {ι : Type*} (L : Filter ι) (e x y : ι → ℝ) : Prop :=
  Tendsto (fun i => (x i - y i) / (e i)^2) L (𝓝 0)

namespace Matches
variable {ι : Type*} {L : Filter ι} {e x y z u v : ι → ℝ} {a b : ℝ}

theorem of_eq (h : ∀ᶠ i in L, x i = y i) : Matches L e x y := by
  unfold Matches
  apply (tendsto_const_nhds (x := (0:ℝ))).congr'
  filter_upwards [h] with i hi
  rw [hi,sub_self,zero_div]

theorem of_cube (he : Tendsto e L (𝓝 0)) (hp : ∀ᶠ i in L, 0 < e i)
    (h : Tendsto (fun i => (x i - y i) / (e i)^3) L (𝓝 a)) : Matches L e x y := by
  have hh := h.mul he
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [hp] with i hi
  field_simp

theorem symm (h : Matches L e x y) : Matches L e y x := by
  unfold Matches at *
  have hh := h.neg
  rw [neg_zero] at hh
  apply hh.congr'
  filter_upwards with i
  ring

theorem trans (h : Matches L e x y) (g : Matches L e y z) : Matches L e x z := by
  unfold Matches at *
  have hh := h.add g
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards with i
  ring

theorem add (h : Matches L e x y) (g : Matches L e u v) :
    Matches L e (fun i => x i + u i) (fun i => y i + v i) := by
  unfold Matches at *
  have hh := h.add g
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards with i
  ring

theorem sub (h : Matches L e x y) (g : Matches L e u v) :
    Matches L e (fun i => x i - u i) (fun i => y i - v i) := by
  unfold Matches at *
  have hh := h.sub g
  rw [sub_zero] at hh
  apply hh.congr'
  filter_upwards with i
  ring

theorem mul_right (h : Matches L e x y) (hz : Tendsto z L (𝓝 a)) :
    Matches L e (fun i => x i * z i) (fun i => y i * z i) := by
  unfold Matches at *
  have hh := h.mul hz
  rw [zero_mul] at hh
  apply hh.congr'
  filter_upwards with i
  ring

theorem mul_left (h : Matches L e x y) (hz : Tendsto z L (𝓝 a)) :
    Matches L e (fun i => z i * x i) (fun i => z i * y i) := by
  unfold Matches at *
  have hh := hz.mul h
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards with i
  ring

theorem const_mul (h : Matches L e x y) (c : ℝ) :
    Matches L e (fun i => c * x i) (fun i => c * y i) :=
  h.mul_left tendsto_const_nhds

theorem mul (h : Matches L e x y) (g : Matches L e u v)
    (hu : Tendsto u L (𝓝 a)) (hy : Tendsto y L (𝓝 b)) :
    Matches L e (fun i => x i * u i) (fun i => y i * v i) :=
  (h.mul_right hu).trans (g.mul_left hy)

theorem square (h : Matches L e x y) (hx : Tendsto x L (𝓝 a)) (hy : Tendsto y L (𝓝 b)) :
    Matches L e (fun i => x i ^ 2) (fun i => y i ^ 2) := by
  simp only [sq]
  exact h.mul h hx hy

theorem limit (h : Matches L e x y) (he : Tendsto e L (𝓝 0))
    (hp : ∀ᶠ i in L, 0 < e i) (hy : Tendsto y L (𝓝 a)) : Tendsto x L (𝓝 a) := by
  unfold Matches at h
  have hh := (h.mul (he.pow 2)).add hy
  rw [zero_mul,zero_add] at hh
  apply hh.congr'
  filter_upwards [hp] with i hi
  rw [div_mul_cancel₀ _ (pow_pos hi 2).ne',sub_add_cancel]

theorem div_const_target (h : Matches L e x y) (g : Matches L e u (fun _ => a))
    (hu : Tendsto u L (𝓝 a)) (hy : Tendsto y L (𝓝 b)) (ha : 0 < a) :
    Matches L e (fun i => x i / u i) (fun i => y i / a) := by
  unfold Matches at *
  have hd := ((h.mul_const a).sub (g.mul hy)).div (hu.mul_const a)
    (mul_pos ha ha).ne'
  rw [zero_mul,zero_mul,sub_zero,zero_div] at hd
  apply hd.congr'
  filter_upwards [hu.eventually (lt_mem_nhds ha)] with i hi
  rw [Pi.div_apply]
  have hg : (x i / u i - y i / a) = ((x i-y i)*a - (u i-a)*y i) / (u i*a) := by
    field_simp
    ring
  rw [hg]
  ring

end Matches
end ThreeBody.Release.Power
