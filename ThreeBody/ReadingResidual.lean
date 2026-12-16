module

public import ThreeBody.ReadingChannels

/-! # From bounds on the fourteen derivative remainders to one inverse row -/
@[expose] public section
noncomputable section
namespace ThreeBody.Recovery.Stored

variable {d : Data} {D : ℤ} {v : State} {y : Report} {b : Row}

def error (d : Data) (D : ℤ) (j : Slot) : ℝ :=
  val d.e₁ j + 2/(D:ℝ)*val d.e₂ j + 27/(4*(D:ℝ)^2)*val d.tail j

def toll (d : Data) (D : ℤ) (b : Row) : ℝ :=
  ∑ j : Slot, |val b j| * error d D j

def charge (d : Data) (D : ℤ) (i : Fin 12) (b : Row) : ℝ :=
  (residual d i b:ℝ) + (quadratic d b:ℝ)*(2/(D:ℝ)) + toll d D b

/-- The same 78 directional changes are used for all fourteen readings.
Their usual values are the derivatives of the quadratic monomials. -/
def Tangent (d : Data) (D : ℤ) (v : State) (y : Report) : Prop :=
  ∃ z : Fin 78 → ℝ, (∀ k, |z k| ≤ 2/(D:ℝ)*‖v‖) ∧
    ∀ j, |(scale:ℝ)*y j - action d.linear v j - action d.quad z j| ≤ error d D j * ‖v‖

lemma toll_eq (hb : b.length=14) :
    toll d D b = (dot (b.map abs) d.e₁:ℝ) +
      2/(D:ℝ)*(dot (b.map abs) d.e₂:ℝ) + 27/(4*(D:ℝ)^2)*(dot (b.map abs) d.tail:ℝ) := by
  rw [abs_real hb,abs_real hb,abs_real hb,Finset.mul_sum,Finset.mul_sum,
    ←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by unfold error; ring)

lemma error_bound {z : Fin 78 → ℝ} (b : Row)
    (h : ∀ j, |(scale:ℝ)*y j - action d.linear v j - action d.quad z j| ≤ error d D j * ‖v‖) :
    |(scale:ℝ)*applyRow b y - applyRow b (action d.linear v) -
      applyRow b (action d.quad z)| ≤ toll d D b * ‖v‖ := by
  rw [applyRow,applyRow,applyRow,toll,Finset.mul_sum,
    ←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum (fun j _ => ?_)
  have he := mul_le_mul_of_nonneg_left (h j) (abs_nonneg (val b j))
  rw [←abs_mul, ← mul_assoc] at he
  convert he using 2
  ring

lemma row_bound (hb : b.length=14) (ha : d.linear.length=12) (hq : d.quad.length=78)
    (hD : 0 < D) (hy : Tangent d D v y) (i : Fin 12) :
    |(divisor:ℝ)*scale*v i - scale*applyRow b y| ≤ charge d D i b * ‖v‖ := by
  obtain ⟨z,hz,he⟩ := hy
  have h₁ := linear_bound hb ha i v
  have h₂ := quadratic_bound hb hq (by positivity) hz
  have h₃ := error_bound b he
  unfold charge
  rw [add_mul,add_mul,mul_assoc (quadratic d b:ℝ)]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃]

end ThreeBody.Recovery.Stored
