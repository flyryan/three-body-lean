module

public import Tilt.Algebraic

/-! Geometry of the edge coordinates over an arbitrary field of coefficients. -/
@[expose] public section
noncomputable section
namespace Tilt

variable {F : Type} [Field F] [Algebra ℝ F] {D : Derivation ℤ F F}
  {L : Type} [Field L] [Algebra L F]
  {R : F} {i j : Edge F}

theorem Pair.coord (p : Pair i j) (t : Turning D R i) :
    ∃ x y : ℝ, y ≠ 0 ∧
    j.A = algebraMap ℝ F x * i.A - algebraMap ℝ F y * i.B ∧
    j.B = algebraMap ℝ F y * i.A + algebraMap ℝ F x * i.B := by
  obtain ⟨x,-,hx⟩ := p.dot
  obtain ⟨y,hy,hh⟩ := p.det
  have := t.nn
  refine ⟨x/i.L,y/i.L,div_ne_zero hy t.pos.ne',?_⟩
  rw [map_div₀,map_div₀,← hx,← hh]
  constructor
  · field_simp
    linear_combination -j.A * t.norm
  · field_simp
    linear_combination -j.B * t.norm

omit [Algebra ℝ F] in
theorem root_mem {x : F} (h : x^2 ∈ algebraicClosure L F) : x ∈ algebraicClosure L F :=
  mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (by decide : 0 < (2 : ℕ))
    (mem_algebraicClosure_iff.mp h))

theorem Turning.coords (t : Turning D R i) (re : ∀ x, algebraMap ℝ F x ∈ algebraicClosure L F)
    (hh : i.h ∈ algebraicClosure L F) :
    i.A ∈ algebraicClosure L F ∧ i.B ∈ algebraicClosure L F := by
  let H := algebraicClosure L F
  have nn : 1+i.h^2 ≠ 0 := right_ne_zero_of_mul (t.nh ▸ t.nn)
  have h : i.A ∈ H := root_mem (by
    rw [(eq_div_iff nn).mpr t.nh]
    exact H.div_mem (re _) (H.add_mem H.one_mem (pow_mem hh 2)))
  refine ⟨h, ?_⟩
  convert H.mul_mem hh h using 1
  rw [Edge.h,div_mul_cancel₀ _ t.an]

theorem Turning.others (t : Turning D R i) (p : Pair i j) (u : Turning D R j)
    (re : ∀ x, algebraMap ℝ F x ∈ algebraicClosure L F)
    (hi : i.A ∈ algebraicClosure L F) (hb : i.B ∈ algebraicClosure L F)
    (hr : R ∈ algebraicClosure L F) :
    j.A ∈ algebraicClosure L F ∧ j.B ∈ algebraicClosure L F ∧ j.d ∈ algebraicClosure L F := by
  let H := algebraicClosure L F
  obtain ⟨x,y,-,ha,hc⟩ := p.coord t
  have a : j.A ∈ H := ha.symm ▸ H.sub_mem (H.mul_mem (re x) hi) (H.mul_mem (re y) hb)
  have b : j.B ∈ H := hc.symm ▸ H.add_mem (H.mul_mem (re y) hi) (H.mul_mem (re x) hb)
  exact ⟨a,b,root_mem (u.sq.symm ▸ H.add_mem (H.mul_mem hr (pow_mem a 2)) (pow_mem b 2))⟩

theorem Edge.abc (re : ∀ x, algebraMap ℝ F x ∈ algebraicClosure L F)
    (h : i.A ∈ algebraicClosure L F ∧ i.B ∈ algebraicClosure L F ∧ i.d ∈ algebraicClosure L F) :
    i.a ∈ algebraicClosure L F ∧ i.b ∈ algebraicClosure L F ∧ i.c ∈ algebraicClosure L F := by
  let H := algebraicClosure L F
  have m : i.weight ∈ H := H.div_mem (H.neg_mem (re _)) (pow_mem h.2.2 3)
  exact ⟨H.mul_mem m (pow_mem h.1 2), H.mul_mem m (pow_mem h.2.1 2),
    H.mul_mem m (H.mul_mem h.1 h.2.1)⟩

theorem Turning.deriv (t : Turning D R i) :
    D i.d = (D R * i.A^2 + 2*R*i.A*i.B - 2*i.A*i.B) / (2*i.d) := by
  have : CharZero F := (RingHom.charZero_iff (algebraMap ℝ F).injective).mp inferInstance
  have g := congrArg D t.sq
  simp only [D.leibniz_pow, D.leibniz, map_add, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.reduceSub, pow_one, smul_eq_mul,t.dA,t.dB] at g
  apply (eq_div_iff (mul_ne_zero (by norm_num) t.nz)).mpr
  linear_combination g

theorem Turning.d_hull (t : Turning D R i)
    (hi : i.A ∈ algebraicClosure L F) (hb : i.B ∈ algebraicClosure L F)
    (hr : R ∈ algebraicClosure L F) (hd : i.d ∈ algebraicClosure L F) :
    D i.d ∈ hull L (D R) := by
  let H := algebraicClosure L F
  let U := hull L (D R)
  have h₂ : (2 : F) ∈ H := by simp
  have hv : D R ∈ U := Algebra.self_mem_adjoin_singleton H (D R)
  rw [t.deriv,div_eq_mul_inv]
  exact U.mul_mem (U.sub_mem (U.add_mem (U.mul_mem hv (capped _ (pow_mem hi 2)))
    (capped _ (H.mul_mem (H.mul_mem (H.mul_mem h₂ hr) hi) hb)))
    (capped _ (H.mul_mem (H.mul_mem h₂ hi) hb))) (capped _ (H.inv_mem (H.mul_mem h₂ hd)))

end Tilt
