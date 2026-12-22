module

public import LinePivot.Symmetry

@[expose] public section
namespace LineChart
noncomputable section
open scoped Matrix Classical
open Four LineGuard LineBasis LineArea Finset 

local notation "ps" => PowerSeries ℝ

namespace Frame
variable {F : Frame} {s m k t β δ : ℝ}

lemma Good.pivot_vec (q : F.Good (t/δ) m) (e : 4*β^2=1) (d : δ≠0) :
    let r := 1/(β*δ)
    q.pivot.T=β • EqualStep.shape (r*δ) (r*t) := by
  intro r
  have b:=left_ne_zero_of_mul (LineBasis.normalize e d)
  funext i
  rw [q.pivot_first]
  rcases LinePencil.labels i with rfl|rfl|rfl|rfl <;>
    simp only [Y,EqualStep.shape,Pi.smul_apply,smul_eq_mul,Matrix.cons_val,r] <;>
    field_simp <;> ring

lemma Good.pivot_vanish {a p g : ℝ}
    (f : Family (k • F.N (t/δ)) F.u F.v (k*F.L (t/δ)) a β δ t p g)
    (e : 4*β^2=1) (d : δ≠0)
    (q : F.Good (t/δ) ((1/(β*δ)*a)*k)) (n : ℕ) :
    test q.pivot n = 0 := by
  let r:=1/(β*δ)
  have z : r≠0:=div_ne_zero one_ne_zero (LineBasis.normalize e d)
  obtain ⟨J,P,L,Z,o⟩:=f.data r z
  have ledger : Ledger q.pivot.mass q.pivot.u q.pivot.v q.pivot.rate 1 β (r*δ) (r*t)
      (r*p) ((r*g)^2) J P L Z := by
    have j:=absorb o
    rw [smul_smul,←mul_assoc] at j
    exact j
  exact pass q.pivot_fit (Axes.from_ledger ledger e (q.pivot_vec e d)).law n

end Frame

end

end LineChart
