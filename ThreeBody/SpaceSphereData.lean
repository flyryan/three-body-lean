module

public import ThreeBody.SpaceSymmetry

/-! # A homogeneous field and 26 bounded coordinates -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

abbrev Sphere := Phase × ℝ × ℝ

def height (p : Phase) (t : ℝ) : ℝ := (Real.sqrt (1 + sizeSq p + t^2))⁻¹

def pack (p : Phase) (t : ℝ) : Sphere := (height p t • p,height p t * t,height p t)

def dot (p q : Phase) : ℝ :=
  ⟪p.1.1,q.1.1⟫ + ⟪p.1.2.1,q.1.2.1⟫ + ⟪p.1.2.2,q.1.2.2⟫ +
  ⟪p.2.1,q.2.1⟫ + ⟪p.2.2.1,q.2.2.1⟫ + ⟪p.2.2.2,q.2.2.2⟫

def hd₁ (M : Masses) (h : ℝ) (p : Phase) :=
  α₁ M * ‖p.2.1‖^2 / 8 - h^2 * c₁ M
def hd₂ (M : Masses) (h : ℝ) (p : Phase) :=
  α₂ M * ‖p.2.2.1‖^2 / 8 - h^2 * c₂ M
def hd₃ (M : Masses) (h : ℝ) (p : Phase) :=
  α₃ M * ‖p.2.2.2‖^2 / 8 - h^2 * c₃ M

def hA₁ (M : Masses) (e h : ℝ) (p : Phase) :=
  r₃ p * hd₂ M h p + r₂ p * hd₃ M h p - M.m₃⁻¹ * ⟪b₂ p,b₃ p⟫ - e * r₂ p * r₃ p
def hA₂ (M : Masses) (e h : ℝ) (p : Phase) :=
  r₁ p * hd₃ M h p + r₃ p * hd₁ M h p - M.m₁⁻¹ * ⟪b₃ p,b₁ p⟫ - e * r₃ p * r₁ p
def hA₃ (M : Masses) (e h : ℝ) (p : Phase) :=
  r₂ p * hd₁ M h p + r₁ p * hd₂ M h p - M.m₂⁻¹ * ⟪b₁ p,b₂ p⟫ - e * r₁ p * r₂ p

def hY₁ (M : Masses) (e h : ℝ) (p : Phase) :=
  Y (hA₁ M e h p) (D₁ M p) p.1.1 p.2.1
def hY₂ (M : Masses) (e h : ℝ) (p : Phase) :=
  Y (hA₂ M e h p) (D₂ M p) p.1.2.1 p.2.2.1
def hY₃ (M : Masses) (e h : ℝ) (p : Phase) :=
  Y (hA₃ M e h p) (D₃ M p) p.1.2.2 p.2.2.2

def numerator (M : Masses) (e h : ℝ) (p : Phase) :=
  db p.1.1 p.2.1 (X₁ M p) (hY₁ M e h p) +
  db p.1.2.1 p.2.2.1 (X₂ M p) (hY₂ M e h p) +
  db p.1.2.2 p.2.2.2 (X₃ M p) (hY₃ M e h p)

/-- Clear the perimeter denominator before applying the sphere normalization. -/
def poly (M : Masses) (e h : ℝ) (p : Phase) : Phase :=
  (R p • (X₁ M p,X₂ M p,X₃ M p),
   R p • hY₁ M e h p - (2:ℝ) • Lt p.1.1 (numerator M e h p),
   R p • hY₂ M e h p - (2:ℝ) • Lt p.1.2.1 (numerator M e h p),
   R p • hY₃ M e h p - (2:ℝ) • Lt p.1.2.2 (numerator M e h p))

def n (M : Masses) (e : ℝ) (v : Sphere) : Phase := v.2.2 • poly M e v.2.2 v.1

def ell (v : Sphere) : ℝ := R v.1 * vol v.1

def chi (M : Masses) (e : ℝ) (v : Sphere) : ℝ := dot v.1 (n M e v) + v.2.1 * ell v

/-- The last coordinate is the reciprocal length in one higher dimension.
All denominators in the state variables have been removed. -/
def sphereField (M : Masses) (e : ℝ) (v : Sphere) : Sphere :=
  (n M e v - chi M e v • v.1, ell v - chi M e v * v.2.1, -chi M e v * v.2.2)

lemma sphere_roots (M : Masses) (e : ℝ) (v : Sphere) :
    (sphereField M e v).1.1 = v.2.2 • R v.1 • (field M e v.1).1 - chi M e v • v.1.1 := rfl

lemma sphere_height (M : Masses) (e : ℝ) (v : Sphere) :
    (sphereField M e v).2.2 = -chi M e v * v.2.2 := rfl

lemma height_denom (p : Phase) (t : ℝ) : 1 ≤ 1 + sizeSq p + t^2 := by
  linarith only [sizeSq_nonneg p,sq_nonneg t]

lemma height_pos (p : Phase) (t : ℝ) : 0 < height p t :=
  inv_pos.mpr (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (height_denom p t)))

lemma height_le (p : Phase) (t : ℝ) : height p t ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (height_denom p t))

lemma pack_phase (p : Phase) (t : ℝ) : (height p t)⁻¹ • (pack p t).1 = p :=
  inv_smul_smul₀ (height_pos p t).ne' _

lemma pack_time (p : Phase) (t : ℝ) : (height p t)⁻¹ * (pack p t).2.1 = t :=
  inv_mul_cancel_left₀ (height_pos p t).ne' _

end ThreeBody.Space
