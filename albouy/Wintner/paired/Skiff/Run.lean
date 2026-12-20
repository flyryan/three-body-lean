module

public import Skiff.Raise

@[expose] public section
noncomputable section
namespace Skiff
open Set Filter Topology Four Tilt Harbor Ferry Brine
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
variable {n₀ n₁ : ℕ} {l r₀ r₁ : ℝ→ℝ}
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
lemma next_alpha (p : Duo c z w g f) (e : Compass c z w Z A)
    (u : Track n₀ (unit z)) (d : Grid n₀ (speed z w))
    (r : Grid n₀ (axis z)) (a : Grid n₀ (pull f)) :
    Track (n₀+1) (α z w) := by
  have b:=(enhanced p e u d r a).delay
  refine (b.add (track_const _ (√(2*c)))).down (m:=n₀+1) (by omega) |>.congr ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s x
  rw [mul_div_cancel_left₀ _ (by positivity),sub_add_cancel]

lemma radial_vector (w : ℝ→V ℝ) {s:ℝ} (a : 0<radius z (s^3)) (h : 0<s) :
    speed z w s=α z w s • axis z s+
      ((s^3)⁻¹ • ((unit z s)⁻¹ • arm z w s)) ⨯₃ axis z s := by
  have u : unit z s≠0 := by unfold unit;positivity
  rw [arm_eq w a h,inv_smul_smul₀ u,unit_turn,inv_smul_smul₀ (by positivity : s^3≠0)]
  change _ = α z w s • axis z s + (axis z s ⨯₃ speed z w s) ⨯₃ axis z s
  have b : axis z s ⬝ᵥ axis z s=1:=normalized z a
  rw [cross_cross_eq_smul_sub_smul,b,one_smul,dotProduct_comm (speed z w s),α]
  abel

lemma Grid.delay (x₀ : Grid n₀ x) :
    Grid (n₀+3) (fun t=>(t^3)⁻¹ • x t) := by
  intro i
  simp only [Pi.smul_apply,smul_eq_mul,←div_eq_inv_mul]
  exact (x₀ i).delay

structure Step (z w : ℝ→V ℝ) (n : ℕ) : Prop where
  size : Track n (unit z)
  direction : Grid n (axis z)
  rate : Grid n (speed z w)

lemma begin_pair (p : Duo c z w g f) (e : Compass c z w Z A) : Step z w 0 :=
  ⟨track_zero (scale p e), grid_zero (e.bearing.comp clock),
    grid_zero (e.velocity_vector.comp clock)⟩

lemma Step.raise (b : Step z w n₀) (p : Duo c z w g f) (e : Compass c z w Z A)
    (a : Grid n₀ (pull f)) : Step z w (n₀+1) := by
  have j:=keep_arm p e b.size b.direction a
  have x:=(next_axis p e b.size b.direction j).down (n₁:=n₀+1) (by omega)
  refine ⟨next_unit p e b.size b.rate b.direction a,x,?_⟩
  have d:=(j.smul (b.size.inverse (scale p e) (pos p.mass).ne')).delay
  refine ((x.smul (next_alpha p e b.size b.rate b.direction a)).add
    ((d.down (by omega)).cross x)).congr ?_
  filter_upwards [clock.eventually p.pos,eventually_gt_atTop (0:ℝ)] with s h t
  exact (radial_vector w h t).symm

end Skiff
