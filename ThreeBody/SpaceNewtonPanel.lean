module

public import ThreeBody.SpaceNewtonResidual
public import ThreeBody.SpaceNewtonEndpoint

/-! # An executable rational test for one signed physical interval -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

open Local
variable {p q : Coeff} {b c : ℤ}

variable {U Vₚ W : Vec} {l l₁ l₂ : Lines} {R : ℕ}

variable {L : Law} {J : Whole} {r δ ε η : ℚ}

structure Panel where
  scale : ℕ
  span : ℚ
  gap : ℚ
  dq : ℚ
  dv : ℚ
  pos : Lines
  poles : Vec

def Panel.after (g : Panel) (b : Box) : Box where
  time := b.time + g.span
  q := terminal g.scale 1 g.pos
  v := terminal g.scale g.span (differentiate g.pos)
  eq := g.dq
  ev := g.dv

def Panel.qStart (g : Panel) (b : Box) :=
  b.eq + delta b.q (initial g.scale 1 g.pos)
def Panel.vStart (g : Panel) (b : Box) :=
  |g.span| * (b.ev + delta b.v (initial g.scale g.span (differentiate g.pos)))

/-- Includes both the polynomial's acceleration defect and the response
of the Newton force to all admissible position errors. -/
@[noinline] def Panel.charge (g : Panel) (L : Law) : ℚ :=
  discrepancy L g.scale g.span g.gap g.pos (differentiate (differentiate g.pos)) g.poles +
    g.span^2 * (4 * L.total / g.gap^3) * g.dq

def Panel.Valid (g : Panel) (L : Law) (b : Box) : Prop :=
  0 < g.scale ∧ g.span ≠ 0 ∧ 0 < g.gap ∧ 0 ≤ g.dq ∧ 0 ≤ g.dv ∧
  pairChecks g.scale (g.gap+2*g.dq) g.pos g.poles = true ∧
  g.qStart b + |g.span| * g.dv < g.dq ∧ g.vStart b + g.charge L ≤ |g.span| * g.dv

instance (g : Panel) (L : Law) (b : Box) : Decidable (g.Valid L b) := by
  unfold Panel.Valid
  infer_instance

def check (L : Law) (b : Box) (g : Panel) : Bool := decide (g.Valid L b)

noncomputable def Panel.path (g : Panel) := curve g.scale g.pos
noncomputable def Panel.tangent (g : Panel) := curve g.scale (differentiate g.pos)
noncomputable def Panel.second (g : Panel) := curve g.scale (differentiate (differentiate g.pos))

variable {g : Panel} {B₀ : Box}

theorem Panel.Valid.margin (hg : g.Valid L B₀) (hx : x ∈ Icc (0:ℝ) 1) :
    Apart (g.path x) ((g.gap:ℝ)+2*g.dq) := by
  have ha := distances hg.1 hg.2.2.2.2.2.1 hx
  rwa [Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat] at ha

theorem Panel.Valid.residual (hg : g.Valid L B₀) (hl : L.Matches M) (hx : x ∈ Icc (0:ℝ) 1) :
    ‖(g.span:ℝ)^2 • M.accel (g.path x) - g.second x‖ +
      (g.span:ℝ)^2 * rate M g.gap * g.dq ≤ (g.charge L:ℝ) := by
  have h₁ : g.gap ≤ g.gap + 2*g.dq :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num) hg.2.2.2.1)
  have he := discrepancy_bound hl hg.1 hg.2.2.1 h₁ hg.2.2.2.2.2.1 hx g.span
    (differentiate (differentiate g.pos))
  rw [Panel.charge,Rat.cast_add]
  refine add_le_add he ?_
  simp only [rate,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,hl.sum]
  exact le_rfl

theorem Panel.Valid.charge_nonneg (hg : g.Valid L B₀) (hl : L.Matches M) :
    0 ≤ (g.charge L:ℝ) := by
  have hd : 0 < (g.gap:ℝ) := by exact_mod_cast hg.2.2.1
  have he : 0 ≤ (g.dq:ℝ) := by exact_mod_cast hg.2.2.2.1
  exact (add_nonneg (norm_nonneg _) (mul_nonneg
    (mul_nonneg (sq_nonneg _) (rate_nonneg M hd)) he)).trans (hg.residual hl (left_mem_Icc.mpr zero_le_one))

end Newton

end ThreeBody.Space
