module

public import Skiff.Grid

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
lemma clock : Tendsto (fun t:ℝ=>t^3) atTop atTop := tendsto_pow_atTop (by decide)

lemma timewarp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ ψ : ℝ→E}
    (a : ∀ᶠ s in atTop,HasDerivAt φ (ψ s) s) :
    ∀ᶠ t in atTop,HasDerivAt (fun s=>φ (s^3)) ((3*t^2) • ψ (t^3)) t := by
  filter_upwards [clock.eventually a] with t k
  have h : HasDerivAt (fun s:ℝ=>s^3) (3*t^2) t := by simpa using (hasDerivAt_id' t).fun_pow 3
  exact k.scomp (h:=fun s:ℝ=>s^3) t h

def unit (z : ℝ→V ℝ) (s : ℝ) := √(radius z (s^3))/s
def axis (z : ℝ→V ℝ) (s : ℝ) := direction z (s^3)
def pace (w : ℝ→V ℝ) (s : ℝ) := s • w (s^3)
def speed (z w : ℝ→V ℝ) (s : ℝ) := drift w (radius z) (s^3)
def pull (f : ℝ→V ℝ) (s : ℝ) := s^7 • f (s^3)
def arm (z w : ℝ→V ℝ) (s : ℝ) := s^2 • momentum z w (s^3)
def work (z w : ℝ→V ℝ) (c s : ℝ) := s^5 * energy w (radius z) c (s^3)
def α (z w : ℝ→V ℝ) (s : ℝ) := axis z s ⬝ᵥ speed z w s
def ρ (c : ℝ) := lead c ^ ((↑(3:ℕ):ℝ)⁻¹)

lemma pos (p : 0<c) : 0<ρ c := Real.rpow_pos_of_pos (lead_pos p) _
lemma standard (p : 0<c) : ρ c ^3 =lead c :=
  Real.rpow_inv_natCast_pow (lead_pos p).le (by decide)

lemma unit_eq (z : ℝ→V ℝ) (s : ℝ) :
    unit z s^3 = step (radius z) (s^3) := by
  rw [unit,step,div_pow,pow_succ,Real.sq_sqrt (show 0≤ radius z (s^3) from len_ge _)]

lemma unit_sq (z : ℝ→V ℝ) (s : ℝ) :
    unit z s^2 = radius z (s^3)/s^2 := by
  rw [unit,div_pow,Real.sq_sqrt (show 0≤ radius z (s^3) from len_ge _)]

variable (p : Duo c z w g f) (e : Compass c z w Z A)
include p e in
lemma scale : Tendsto (unit z) atTop (𝓝 (ρ c)) := by
  have h := (scale_step p e.toParabolic).comp clock
  have h' : Tendsto (fun t=>unit z t^3) atTop (𝓝 (lead c)) := by
    simpa only [Function.comp_def,unit_eq,lead] using h
  refine (h'.rpow_const (p:=((↑(3:ℕ):ℝ)⁻¹)) (Or.inl (lead_pos p.mass).ne')).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t v
  exact Real.pow_rpow_inv_natCast (show 0≤unit z t by unfold unit;positivity) (by decide)

end Skiff
