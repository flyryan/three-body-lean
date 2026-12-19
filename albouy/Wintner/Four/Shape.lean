module

public import Four.Panel

/-! Homographic motions admit constant coordinates after one common scaling. -/
@[expose] public section
noncomputable section
namespace Four
open Tilt
open scoped Matrix
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {D : Derivation ℤ F F} {q : Row ι F} {x y e f n : V F}
  {a b : ι → F} {r : F}

structure Shape (D : Derivation ℤ F F) (q : Row ι F) (r : F) (e f n : V F) : Prop where
  frame : Ortho e f n
  pos : 0 < r
  constant : ∀ i j, Panel D e f (r⁻¹ • (q j-q i))

theorem panel_from_gram (t : Ortho e f n) (h : D (y ⬝ᵥ e) = 0)
    (k : D (y ⬝ᵥ y) = 0) (s : y ⬝ᵥ n = 0) : Panel D e f y := by
  have eq := t.resolve y
  rw [s,zero_smul,add_zero] at eq
  refine ⟨_,h,_,?_,eq⟩
  change D (y ⬝ᵥ f) = 0
  have m : y ⬝ᵥ y = (y ⬝ᵥ e)^2 + (y ⬝ᵥ f)^2 := by
    calc
      _ = y ⬝ᵥ ((y ⬝ᵥ e) • e + (y ⬝ᵥ f) • f) := congrArg (y ⬝ᵥ ·) eq
      _ = _ := by rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,sq,sq]
  apply constant_sq
  rw [m,map_add,D.leibniz_pow,h,smul_zero,smul_zero,zero_add] at k
  exact k

theorem Chart.shape [Roots F] (t : Chart D q x y a b) (u : D (Bcoef x y) = 0)
    (v : D (Ccoef x y) = 0) :
    ∃ r e f n, Shape D q r e f n := by
  let r := len x
  let e := unit x
  let n := unit (x ⨯₃ y)
  let f := n ⨯₃ e
  have rp : 0 < r := len_pos (free_left t.free)
  have nn : n ⬝ᵥ n = 1 := unit_one t.free
  have en : e ⬝ᵥ e = 1 := unit_one (free_left t.free)
  have ne : n ⬝ᵥ e = 0 := by
    dsimp only [n,e,unit]
    rw [smul_dotProduct,dotProduct_smul,dot_normal,smul_zero,smul_zero]
  have ort : Ortho e f n := ⟨en,by
    dsimp only [f]
    rw [cross_dot_cross,nn,en,ne,zero_mul,mul_one,sub_zero],
    nn,dot_cross_self _ _,ne,dot_self_cross _ _,rfl⟩
  have point : Panel D e f (r⁻¹ • y) := by
    refine panel_from_gram ort ?_ ?_ ?_
    · dsimp only [e,unit,r]
      rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,dotProduct_comm y,←mul_assoc,
        ←sq,inv_pow,len_sq,mul_comm,←div_eq_mul_inv]
      exact u
    · dsimp only [r]
      rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,←mul_assoc,←sq,inv_pow,
        len_sq,mul_comm,←div_eq_mul_inv]
      exact v
    · dsimp only [n,unit]
      rw [smul_dotProduct,dotProduct_smul,dot_cross_self,smul_zero,smul_zero]
  refine ⟨r,e,f,n,ort,rp,?_⟩
  intro i j
  have A : Panel D e f (r⁻¹ • x) := Panel.left
  rw [t.repr,smul_add,smul_comm _ _ x,smul_comm _ _ y]
  exact (A.scale ((still D).sub_mem (t.da _) (t.da _))).plus
    (point.scale ((still D).sub_mem (t.db _) (t.db _)))

end Four
