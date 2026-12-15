module

public import ThreeBody.SpaceFlyoutWaveField

/-! # Product rules on the normalized clock, including negative powers -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Sparse
variable {s l p b e : ℝ} {x : State} {W : ℝ → State} {N : ℕ} {z w : ℂ}
def Slope (l s : ℝ) (f : ℝ → ℂ) (v : ℂ) := HasDerivAt f (v/(l:ℂ)) s

namespace Slope
variable {f g : ℝ → ℂ}

lemma change_rate (h : Slope l s f z) (he : z=w) : Slope l s f w := he ▸ h

lemma constant (l s : ℝ) (v : ℂ) : Slope l s (fun _ => v) 0 := by
  rw [Slope,zero_div]
  exact hasDerivAt_const s v

lemma add (h : Slope l s f z) (hg : Slope l s g w) :
    Slope l s (fun t => f t+g t) (z+w) := by
  rw [Slope,add_div]
  exact HasDerivAt.add h hg

lemma sub (h : Slope l s f z) (hg : Slope l s g w) :
    Slope l s (fun t => f t-g t) (z-w) := by
  rw [Slope,sub_div]
  exact HasDerivAt.sub h hg

lemma scale (h : Slope l s f z) (a : ℂ) :
    Slope l s (fun t => a*f t) (a*z) := by
  rw [Slope,mul_div_assoc]
  exact HasDerivAt.const_mul a h

lemma bar (h : Slope l s f z) : Slope l s (fun t => conj (f t)) (conj z) := by
  rw [Slope,←Complex.conj_ofReal l,←map_div₀]
  exact conj_rate h

lemma prod (h : Slope l s f z) (hg : Slope l s g w) :
    Slope l s (fun t => f t*g t) (z*g s + f s*w) := by
  rw [Slope,add_div,←div_mul_eq_mul_div,mul_div_assoc (f s)]
  exact HasDerivAt.mul h hg

lemma wave (n : ℕ) (h : Slope l s f (z+w*f s)) :
    Slope l s (fun t => f t^n) ((n:ℂ)*z*f s^(n-1) + n*w*f s^n) := by
  unfold Slope at h ⊢
  convert! h.fun_pow n using 1
  cases n with
  | zero => simp
  | succ i => rw [Nat.add_sub_cancel,pow_succ];ring

lemma power (n : ℕ) (h : Slope l s f (z*f s)) :
    Slope l s (fun t => f t^n) ((n:ℂ)*z*f s^n) := by
  have hh : Slope l s f (0+z*f s) := h.change_rate (by ring)
  simpa only [mul_zero,zero_mul,zero_add] using wave n hh

lemma signed (n : ℤ) (h : Slope l s f (z*f s)) (hn : f s ≠ 0) :
    Slope l s (fun t => f t^n) ((n:ℂ)*z*f s^n) := by
  cases n with
  | ofNat i => simpa using power i h
  | negSucc i =>
    have he : Slope l s (fun t => (f t)⁻¹) (-z*(f s)⁻¹) := by
      unfold Slope at h ⊢
      convert! h.fun_inv hn using 1
      field_simp
    have hp := power (i+1) he
    simp only [zpow_negSucc,Int.cast_negSucc,inv_pow,Nat.cast_add,Nat.cast_one] at hp ⊢
    apply hp.change_rate
    ring

end Slope

end Tidal.Shooting.Wave.Sparse

end ThreeBody.Space
