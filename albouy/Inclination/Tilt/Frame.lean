module

public import Tilt.Newton

/-! Angular-momentum frame. No sign for the oriented normal is required. -/
@[expose] public section
noncomputable section
namespace Tilt
open scoped Matrix
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {D : Derivation ℤ F F}

theorem constant_sq {a : F} (e : D (a^2) = 0) : D a = 0 := by
  by_cases h : a = 0
  · rw [h,map_zero]
  rw [sq,D.leibniz,smul_eq_mul,← two_mul] at e
  exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by norm_num))).resolve_left h

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem constant_norm {a : V F} (e : diffV D a = 0) : D (a ⬝ᵥ a) = 0 := by
  rw [diffDot,e,zero_dotProduct,dotProduct_zero,add_zero]

def unit [Roots F] (v : V F) := (len v)⁻¹ • v

theorem unit_one [Roots F] {v : V F} (nv : v ≠ 0) : unit v ⬝ᵥ unit v = 1 := by
  rw [unit,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← len_sq]
  have := (len_pos nv).ne'
  field_simp

structure Frame (D : Derivation ℤ F F) (L n e f : V F) (m l o k : F) : Prop where
  basis : Ortho e f n
  split : L = l • e + m • n
  lp : 0 < l
  dm : D m = 0
  dl : D l = 0
  rate : l*o = m*k
  de : diffV D e = o • f
  df : diffV D f = (-o) • e + k • n
  dn : diffV D n = (-k) • f

theorem orient {L n : V F} {m : F} (hn : n ⬝ᵥ n = 1)
    (hm : L ⬝ᵥ n = m) (dl : diffV D L = 0) (dm : D m = 0)
    (h : m^2 < L ⬝ᵥ L) [Roots F] :
    ∃ e f l o k, Frame D L n e f m l o k ∧ l^2 + m^2 = L ⬝ᵥ L := by
  let v := L - m • n
  have vn : v ⬝ᵥ n = 0 := by
    rw [show v=L-m • n from rfl,sub_dotProduct,smul_dotProduct,hn,smul_eq_mul,hm,
      mul_one,sub_self]
  have vs : v ⬝ᵥ v = L ⬝ᵥ L - m^2 := by
    change v ⬝ᵥ (L-m • n) = _
    rw [dotProduct_sub,dotProduct_smul,vn,smul_zero,sub_zero]
    dsimp only [v]
    rw [sub_dotProduct,smul_dotProduct,dotProduct_comm n,hm,smul_eq_mul,sq]
  have nv : v ≠ 0 := by
    intro hv
    rw [hv,zero_dotProduct] at vs
    exact (sub_pos.mpr h).ne vs
  let l := len v
  let e := unit v
  let f := n ⨯₃ e
  have lp : 0 < l := len_pos nv
  have nr : l^2+m^2 = L ⬝ᵥ L := by rw [show l=len v from rfl,len_sq,vs,sub_add_cancel]
  have cl : D l = 0 := constant_sq (by
    rw [show l^2 = L ⬝ᵥ L - m^2 from (len_sq v).trans vs,map_sub,constant_norm dl,
      D.leibniz_pow,dm,smul_zero,smul_zero,sub_zero])
  have en : e ⬝ᵥ e = 1 := unit_one nv
  have ne : n ⬝ᵥ e = 0 := by
    rw [show e=unit v from rfl,unit,dotProduct_smul,dotProduct_comm n,vn,smul_zero]
  have fr : Ortho e f n :=
    ⟨en,by dsimp only [f]; rw [cross_dot_cross,hn,en,ne,zero_mul,mul_one,sub_zero],
      hn,dot_cross_self _ _,ne,dot_self_cross _ _,rfl⟩
  have sp : L = l • e + m • n := by
    change L = l • (l⁻¹ • v) + m • n
    rw [smul_smul,mul_inv_cancel₀ lp.ne',one_smul]
    exact (sub_add_cancel _ _).symm
  have ort : diffV D n ⬝ᵥ e = 0 := by
    have g := congrArg D hm
    rw [diffDot,dl,zero_dotProduct,zero_add,dm,sp,add_dotProduct,smul_dotProduct,
      smul_dotProduct,dotProduct_comm n,diffUnit D n hn,smul_zero,add_zero,
      dotProduct_comm e,smul_eq_mul] at g
    exact (mul_eq_zero.mp g).resolve_left lp.ne'
  let k := -(diffV D n ⬝ᵥ f)
  have dn : diffV D n = (-k) • f := by
    have g := fr.resolve (diffV D n)
    rw [ort,diffUnit D n hn,zero_smul,zero_smul,zero_add,add_zero] at g
    simpa only [k,neg_neg] using g
  let o := m*k/l
  have rate : l*o = m*k := mul_div_cancel₀ _ lp.ne'
  have de : diffV D e = o • f := by
    have g := congrArg (diffV D) sp
    rw [dl,diffV_add,diffV_mul,diffV_mul,cl,dm,dn,zero_smul,add_zero,
      zero_smul,add_zero,smul_smul,mul_neg,neg_smul,← sub_eq_add_neg] at g
    apply smul_right_injective (V F) lp.ne'
    change l • diffV D e = l • (o • f)
    rw [smul_smul,rate]
    exact sub_eq_zero.mp g.symm
  have df : diffV D f = (-o) • e + k • n := by
    change diffV D (n ⨯₃ e) = _
    rw [diffCross,dn,de,map_smul,LinearMap.smul_apply,map_smul,
      ← cross_anticomm e f,fr.top, ← cross_anticomm f n,fr.side,neg_smul,smul_neg,
      neg_neg,smul_neg,add_comm,neg_smul o e]
  exact ⟨e,f,l,o,k,⟨fr,sp,lp,dm,cl,rate,de,df,dn⟩,nr⟩

end Tilt
