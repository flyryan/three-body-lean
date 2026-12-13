module

public import ThreeBody.VelocityRay

/-! # Rational endpoints certify half-lines of real starting velocities -/
@[expose] public section
open ThreeBody.Sundman
namespace ThreeBody.Exact
variable {n : ℕ} {Q V : Triple n}

def scale (V : Triple n) (s : ℚ) : Triple n :=
  (s • V.1,s • V.2.1,s • V.2.2)

theorem embed_scale (V : Triple n) (s : ℚ) : embed (scale V s) = (s:ℝ) • embed V := by
  ext i <;> simp [embed,scale,point]

namespace Parameters
variable (p : Parameters)

/-- Endpoint condition for the lower exclusion. No assumptions on the
other real velocities on the same line are needed. -/
def lowerCheck (Q V : Triple n) :=
  regular Q && !equalSides Q && decide (0 < gain Q V) && p.improves Q V

def upperCheck (Q V : Triple n) :=
  regular Q && !equalSides Q && (p.energy Q V != .lt) && p.slow Q V

theorem lower_ray (h : p.lowerCheck Q V = true) {s : ℝ} (hs : s ≤ 1)
    (b : Space n) (t : ℝ) :
    ¬Collapse p.real (embed Q) b t (s • embed V) := by
  simp only [lowerCheck,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  obtain ⟨⟨⟨hq,hh⟩,hg⟩,hw⟩ := h
  have hn : ¬Uniform.equilateral (embed Q) :=
    mt (equilateral_iff Q).mpr (by simp [hh])
  have hd : 0 < p.inward Q V := of_decide_eq_true ((Bool.and_eq_true _ _).mp hw).1
  have hge : 0 < Round.gain (embed Q) (embed V) := by rw [← gain_cast];exact_mod_cast hg
  have hde : 0 < p.real.inward (embed Q) (embed V) := by
    rw [← p.inward_cast];exact_mod_cast hd
  apply exclude_below ((regular_iff Q).mp hq) hn hde hge _ hs
  exact (p.improves_iff hq (by simp [hh]) hg hd).mp hw

theorem upper_ray (h : p.upperCheck Q V = true) {s : ℝ} (hs : 1 ≤ s) :
    ¬EventuallyCollides p.real (embed Q) (s • embed V) := by
  simp only [upperCheck,Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at h
  obtain ⟨⟨⟨hq,hh⟩,he⟩,hw⟩ := h
  have hn : ¬Uniform.equilateral (embed Q) :=
    mt (equilateral_iff Q).mpr (by simp [hh])
  exact exclude_above ((regular_iff Q).mp hq) hn
    (not_lt.mp (mt (p.energy_correct V hq).1.mpr he)) ((p.slow_iff V hq).mp hw) hs

theorem below_endpoint {a : ℚ} (ha : 0 < a) (h : p.lowerCheck Q (scale V a) = true)
    {s : ℝ} (hs : s ≤ a) (b : Space n) (t : ℝ) :
    ¬Collapse p.real (embed Q) b t (s • embed V) := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hh := p.lower_ray h ((div_le_iff₀ ha').mpr (by simpa using hs)) b t
  rw [embed_scale,smul_smul,div_mul_cancel₀ _ ha'.ne'] at hh
  exact hh

theorem above_endpoint {a : ℚ} (ha : 0 < a) (h : p.upperCheck Q (scale V a) = true)
    {s : ℝ} (hs : (a:ℝ) ≤ s) :
    ¬EventuallyCollides p.real (embed Q) (s • embed V) := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hh := p.upper_ray h ((le_div_iff₀ ha').mpr (by simpa using hs))
  rw [embed_scale,smul_smul,div_mul_cancel₀ _ ha'.ne'] at hh
  exact hh

end Parameters
end ThreeBody.Exact
