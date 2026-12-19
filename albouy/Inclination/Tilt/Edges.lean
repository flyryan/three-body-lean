module

public import Tilt.Mass

/-! Edge lengths, signed areas and shared-label products in the mass frame. -/
@[expose] public section
noncomputable section
namespace Tilt

variable {F : Type} [Field F] [Algebra ℝ F] {M : System}

def System.bond (M : System) (A B : V F) (δ : Idx → Idx → F) (i j : Idx) : Edge F :=
  ⟨A i - A j,B i - B j,δ i j,1/M.m i + 1/M.m j,M.G * M.m i * M.m j⟩

def System.dual (M : System) (i j : Idx) : V F :=
  Pi.single i (M.mass i)⁻¹ - Pi.single j (M.mass j)⁻¹

theorem System.dual_ip (M : System) (x : V F) (i j : Idx) :
    M.ip x (M.dual i j) = x i - x j := by
  rw [System.ip,System.dual,dotProduct_sub,dotProduct_single,dotProduct_single]
  unfold lower
  have mi : (M.mass i:F) ≠ 0 := M.mass_ne i
  have mj : (M.mass j:F) ≠ 0 := M.mass_ne j
  field_simp

variable [LinearOrder F] [IsStrictOrderedRing F] {A B : V F}

theorem square_constant {u : F} {w : ℝ} (hw : 0 < w) (h : u^2 = algebraMap ℝ F w) :
    ∃ p : ℝ, p ≠ 0 ∧ u = algebraMap ℝ F p := by
  have hp := (Real.sqrt_pos.mpr hw).ne'
  have e : u^2 = (algebraMap ℝ F (√w))^2 := by rw [h,← map_pow,Real.sq_sqrt hw.le]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with r | r
  · exact ⟨_,hp,r⟩
  exact ⟨_,neg_ne_zero.mpr hp,by rw [map_neg]; exact r⟩

theorem unshared {a b c G : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hg : 0 < G)
    (h : (G*a*b)^2*(1/b+1/c) = (G*b*c)^2*(1/a+1/b)) : a = c := by
  have mono (u v : ℝ) (hu : 0 < u) (huv : u < v) :
      (G*u*b)^2*(1/b+1/v) < (G*b*v)^2*(1/u+1/b) := by
    have hv := hu.trans huv
    have s : G*u*b < G*b*v := by
      rw [mul_right_comm]
      exact mul_lt_mul_of_pos_left huv (mul_pos hg hb)
    refine lt_trans (mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ s (by positivity) (by decide : (2:ℕ) ≠ 0))
      (by positivity : 0 < 1/b+1/v)) ?_
    apply mul_lt_mul_of_pos_left _ (by positivity)
    rw [add_comm (1/b)]
    gcongr
  rcases lt_trichotomy a c with r | r | r
  · exact ((mono a c ha r).ne h).elim
  · exact r
  apply ((mono c a hc r).ne ?_).elim
  rw [mul_right_comm G c b,mul_right_comm G b a,add_comm (1/b),add_comm (1/c)]
  exact h.symm

namespace Label
variable (l : Label M A B) {i j k : Idx} (δ : Idx → Idx → F)
include l

theorem dual (i j : Idx) :
    M.dual i j = (A i - A j) • A + (B i - B j) • B := by
  rw [l.expand (M.dual i j) (by rw [System.axial,M.dual_ip]; simp),M.dual_ip,M.dual_ip]

theorem norm (h : i ≠ j) :
    (M.bond A B δ i j).A^2 + (M.bond A B δ i j).B^2 =
      algebraMap ℝ F (M.bond A B δ i j).L := by
  have r := congrFun (l.dual i j) i
  have s := congrFun (l.dual i j) j
  simp only [System.dual,Pi.single_apply,Pi.sub_apply,ite_true,ite_false,h,Ne.symm h,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul] at r s
  simp only [System.bond,map_add,one_div,map_inv₀]
  unfold System.mass at r s
  linear_combination s-r

theorem dot (a : i ≠ j) (b : j ≠ k) (c : k ≠ i) :
    (A i-A j)*(A j-A k)+(B i-B j)*(B j-B k) = algebraMap ℝ F (-(M.m j)⁻¹) := by
  have r := congrFun (l.dual i j) j
  have s := congrFun (l.dual i j) k
  simp only [System.dual,Pi.single_apply,Pi.sub_apply,ite_true,ite_false,c,Ne.symm b,Ne.symm a,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,System.mass] at r s
  rw [map_neg,map_inv₀]
  linear_combination s-r

theorem prop (a : i ≠ j) (b : j ≠ k) (c : k ≠ i) :
    Pair (M.bond A B δ i j) (M.bond A B δ j k) := by
  have h := l.dot a b c
  refine ⟨⟨_,neg_ne_zero.mpr (inv_ne_zero (M.pos j).ne'),h⟩,?_,?_⟩
  · apply square_constant (w:=(1/M.m i+1/M.m j)*(1/M.m j+1/M.m k)-(-(M.m j)⁻¹)^2)
    · have pi := M.pos i
      have pj := M.pos j
      have pk := M.pos k
      rw [neg_sq, one_div, one_div, one_div]
      ring_nf
      positivity
    have r := l.norm δ a
    have s := l.norm δ b
    simp only [System.bond] at r s ⊢
    rw [map_sub,map_mul,map_pow,← r,← s,← h]
    ring
  · intro h
    have x := unshared (M.pos i) (M.pos j) (M.pos k) M.gpos h
    simp only [System.bond,x,add_comm]

end Label
end Tilt
