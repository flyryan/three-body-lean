module

public import Skiff.Logarithm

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
lemma from_cube {E:Type} [TopologicalSpace E] {f : ℝ→E} {a : E}
    (k : Tendsto (fun s:ℝ=>f (s^3)) atTop (𝓝 a)) : Tendsto f atTop (𝓝 a) := by
  refine (k.comp (tendsto_rpow_atTop (y:=((↑(3:ℕ):ℝ)⁻¹)) (by positivity))).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t h
  exact congrArg f (Real.rpow_inv_natCast_pow h.le (show 3≠0 by decide))

def lag (z:ℝ→V ℝ) (c:ℝ) (Z A:V ℝ) (t:ℝ) :=
  radius z t * √(radius z t)-t*lead c+(9/10)*lead c*(Z ⬝ᵥ A)*Real.log t

lemma pair_offset (p : Duo c z w g f) (e : Compass c z w Z A)
    (reg : Tendsto (fun t=>t • (radius z t^2 • f t)) atTop (𝓝 (lead c^2 • A)))
    (k : Step z w 1) (a : Grid 1 (pull f)) :
    ∃ b, Tendsto (lag z c Z A) atTop (𝓝 b) := by
  have l : Track 1 (load z w c) :=
    (track_const 1 _).mul (enhanced p e k.size k.rate k.direction a)
  obtain ⟨b,r⟩:=(l.detrend (by decide) (load_limit p e reg) (lamp p)).limit
  refine ⟨b,from_cube (r.congr' ?_)⟩
  filter_upwards [lamp_eq z c] with s h
  rw [h,lag,Real.log_pow,slope]
  push_cast
  ring

variable [Fintype ι]

def shift (m : ι→ℝ) (u : Row ι ℝ) (q : ℝ→Row ι ℝ) (i:ι) (t:ℝ) :=
  mean m u i (q t) - t • u i + Real.log t • force m u i

lemma Study.centre_offset (p : Study m I q v u) (i:ι) :
    ∃ X,Tendsto (shift m u q i) atTop (𝓝 X) := by
  have r (k:Idx) : ∃ b, Tendsto (fun s=>shift m u q i (s^3) k) atTop (𝓝 b) := by
    obtain ⟨b,v⟩:=(((track_const 1 3).mul
      (gain_track p.toExterior (p.all 1).points i k)).detrend (by decide)
      ((tendsto_pi_nhds.mp (gain_limit p.toExterior i) k).const_mul 3)
      (position_rule p.toExterior i k)).limit
    refine ⟨b,v.congr' ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s h
    simp only [home,shift,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,
      Pi.neg_apply,Real.log_pow]
    push_cast
    field_simp
    ring
  choose Y h using r
  exact ⟨Y,from_cube (tendsto_pi_nhds.mpr h)⟩

end Skiff
