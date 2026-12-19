module

public import Tilt.ExchangeBody

/-! The complete inclination alternative in a differential field. -/
@[expose] public section
noncomputable section
namespace Tilt
open scoped Matrix

variable {F : Type} [Field F] [Algebra ℝ F]
  {D : Derivation ℤ F F} {M : System} {q v : Q F} {L N : V F} {r : ℝ}

/-- The parameter is the squared cosine between the two normals. -/
def Inclined (r : ℝ) (L N : V F) : Prop :=
  (L ⬝ᵥ N)^2 = algebraMap ℝ F r * (L ⬝ᵥ L) * (N ⬝ᵥ N)

def Verdict (M : System) (r : ℝ) (L : V F) (q v : Q F) : Prop :=
  (r = 1 ∧ comp q L = 0 ∧ comp v L = 0) ∨ (r = 0 ∧ MirrorPair M L q v)

variable [LinearOrder F] [IsStrictOrderedRing F] [Roots F]

theorem Inclined.square (h : Inclined r L N) (n : N ≠ 0) :
    (L ⬝ᵥ unit N)^2 = algebraMap ℝ F r * (L ⬝ᵥ L) := by
  have nz := (len_pos n).ne'
  rw [unit,dotProduct_smul,smul_eq_mul,mul_pow,inv_pow,h,← len_sq N]
  field_simp

theorem Track.classify (s : Track D M q v) (hn : plane q ≠ 0) (hl : M.spin q v ≠ 0)
    (ang : Inclined r (M.spin q v) (plane q)) :
    Verdict M r (M.spin q v) q v := by
  let L := M.spin q v
  let n := unit (plane q)
  let m := L ⬝ᵥ n
  have nn : n ⬝ᵥ n = 1 := unit_one hn
  have hh : (L ⬝ᵥ L) ≠ 0 := (dot_pos hl).ne'
  have mm : m^2 = algebraMap ℝ F r * (L ⬝ᵥ L) := ang.square hn
  have inside : comp q n = 0 := by
    rw [show n = _ • plane q from rfl,comp_scale,s.planar,smul_zero]
  have sqr : (L-m • n) ⬝ᵥ (L-m • n) = L ⬝ᵥ L - m^2 := by
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,smul_dotProduct,dotProduct_smul,
      dotProduct_comm n L,dotProduct_smul,smul_dotProduct,nn,smul_eq_mul,smul_eq_mul,
      smul_eq_mul]
    dsimp only [m]
    ring
  by_cases flat : L-m • n = 0
  · left
    have eq : L ⬝ᵥ L = m^2 := sub_eq_zero.mp (by rw [← sqr,flat,zero_dotProduct])
    have one : r = 1 := by
      apply (algebraMap ℝ F).injective
      apply mul_right_cancel₀ hh
      rw [map_one,one_mul,← mm,eq]
    have cq : comp q L = 0 := by rw [sub_eq_zero.mp flat,comp_scale,inside,smul_zero]
    have g := comp_diff s.first (M.spin q v)
    rw [s.fixed,comp_zero,add_zero,show comp q (M.spin q v) = 0 from cq] at g
    exact ⟨one,cq,g.symm.trans (funext fun _ => map_zero D)⟩
  right
  have lt : m^2 < L ⬝ᵥ L := sub_pos.mp (sqr ▸ dot_pos flat)
  have dl : diffV D L = 0 := s.fixed
  have dm : D m = 0 := constant_sq (by
    rw [mm,D.leibniz,s.constant r,constant_norm dl,smul_zero,smul_zero,add_zero])
  obtain ⟨e,f,l,o,k,hf,eq⟩ := orient nn (show L ⬝ᵥ n = m from rfl) dl dm lt
  have p : Projected D M q v e f n m l o k := ⟨s,hf,inside,hn⟩
  have mz := p.right (r:=r) (by rw [add_comm (m^2),eq,mm])
  have zer : r = 0 := by
    apply (algebraMap ℝ F).injective
    apply mul_right_cancel₀ hh
    rw [map_zero,zero_mul,← mm,mz,zero_pow (by decide : 2 ≠ 0)]
  rw [mz] at p
  exact ⟨zer,p.swap⟩

end Tilt
