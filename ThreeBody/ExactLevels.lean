module

public import ThreeBody.ExactLaunch
public import ThreeBody.StrictSize
public import ThreeBody.TwoNegative

/-! # Comparing a target energy with the exact count thresholds -/
@[expose] public section
open Set Real
namespace ThreeBody.Exact.Parameters
open ThreeBody.Sundman
variable {n : ℕ} (p : Parameters) {Q : Triple n}

/-- A given energy plus a rational adjustment. Setting V to zero and
s to a kinetic energy also gives access to the binding-energy endpoint. -/
noncomputable def level (Q V : Triple n) (s : ℚ) :=
  p.real.energyOf (embed Q) (embed V) + s

theorem level_offset (Q V : Triple n) (s : ℚ) :
    p.level Q V s + p.real.binding (embed Q) = ((p.size V/2+s : ℚ):ℝ) := by
  unfold level Masses.energyOf
  push_cast
  rw [p.size_cast]
  ring

theorem level_negative (V : Triple n) (s : ℚ) (h : regular Q = true) :
    p.compareEnergy Q V (2*s) 0 = .lt ↔ p.level Q V s < 0 := by
  rw [(p.compare_correct V (2*s) 0 h).1]
  push_cast
  unfold level
  simp only [zero_mul,zero_div,add_zero]
  constructor <;> intro he <;> linarith only [he]

theorem level_size (V : Triple n) (s k : ℚ) (h : regular Q = true) :
    p.compareEnergy Q V (2*s) (2*k) ≠ .lt ↔
      -(p.level Q V s)*√(p.real.spread (embed Q)) ≤ k*kappa p.real := by
  have hi := Sundman.size_pos p.real (ordinary_triangle p.real ((regular_iff Q).mp h))
  rw [ne_eq,(p.compare_correct V _ _ h).1,not_lt]
  push_cast
  rw [← mul_le_mul_iff_left₀ (sqrt_pos.mpr hi),add_mul,
    div_mul_cancel₀ _ (sqrt_pos.mpr hi).ne',zero_mul]
  unfold level
  constructor <;> intro he <;> linarith only [he]

theorem level_above (V : Triple n) (s : ℚ) (h : regular Q = true) :
    p.compareEnergy Q V (2*s) 2 ≠ .lt ↔
      -(kappa p.real/√(p.real.spread (embed Q))) ≤ p.level Q V s := by
  have hi := Sundman.size_pos p.real (ordinary_triangle p.real ((regular_iff Q).mp h))
  simpa [neg_le,le_div_iff₀ (sqrt_pos.mpr hi)] using (p.level_size V s 1 h)

theorem level_two (V : Triple n) (s : ℚ) (h : regular Q = true) :
    p.compareEnergy Q V (2*s) (41/25) ≠ .lt ↔
      -(p.level Q V s)*√(p.real.spread (embed Q)) ≤ 0.82*kappa p.real := by
  have hh := p.level_size V s (41/50) h
  norm_num at hh ⊢
  exact hh

/-- The real launch set. Velocities need not be rational. -/
def launches (Q : Triple n) (b : Space n) (e : ℝ) : Set (Bodies (Space n)) :=
  {U | ∃ t, Collapse p.real (embed Q) b t U ∧ p.real.energyOf (embed Q) U = e}

theorem one_of_unique (Q : Triple n) (b : Space n) (e : ℝ)
    (H : ∃! a : ℝ × Bodies (Space n), Collapse p.real (embed Q) b a.1 a.2 ∧
      p.real.energyOf (embed Q) a.2 = e) : ∃ V, p.launches Q b e = {V} := by
  obtain ⟨⟨t,V⟩,ha,hu⟩ := H
  refine ⟨V,Set.ext fun W => ⟨?_,?_⟩⟩
  · rintro ⟨s,hh⟩
    exact congrArg Prod.snd (hu (s,W) hh)
  rintro (rfl : W = V)
  exact ⟨t,ha⟩

theorem two_of_equilateral (h : regular Q = true) (hs : equalSides Q = true)
    (b : Space n) {e : ℝ} (he : e ∈ Ioo (-p.real.binding (embed Q)) 0) :
    ∃ V W, V ≠ W ∧ p.launches Q b e = {V,W} := by
  obtain ⟨s,_,u,V,_,W,_,_,_,hne,_,_,_,_,hall⟩ := equilateral_pair p.real
    ((regular_iff Q).mp h) ((equilateral_iff Q).mp hs) b he
  refine ⟨V,W,hne,?_⟩
  ext U
  simp only [launches,mem_ofPred_eq,hall,mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ⟨t,⟨_,h₁⟩|⟨_,h₁⟩⟩
    · exact Or.inl h₁
    exact Or.inr h₁
  rintro (h₁|h₁)
  · exact ⟨s,Or.inl ⟨rfl,h₁⟩⟩
  exact ⟨u,Or.inr ⟨rfl,h₁⟩⟩

end ThreeBody.Exact.Parameters
