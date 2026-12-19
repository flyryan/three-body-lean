module

public import Tilt.SymmetricSlopes

/-! Both possible isosceles symmetries use one fixed axis. -/
@[expose] public section
noncomputable section
namespace Tilt
open scoped Matrix
variable {F : Type} [Field F]

def mirror (L x : V F) := x - (2*(x ⬝ᵥ L)/(L ⬝ᵥ L)) • L
def move (L : V F) (b : Bool) (x : V F) := if b then mirror L x else -mirror L x

theorem move_sub (L x y : V F) (b : Bool) : move L b (x-y) = move L b x - move L b y := by
  cases b <;>
    simp only [move,mirror,Bool.false_eq_true,ite_false,ite_true,sub_dotProduct,
      mul_sub,sub_div,sub_smul] <;> abel

theorem move_smul (L x : V F) (b : Bool) (t : F) : move L b (t • x) = t • move L b x := by
  have h : mirror L (t • x) = t • mirror L x := by
    rw [mirror,mirror,smul_dotProduct,smul_eq_mul,smul_sub,smul_smul]
    congr 2
    ring
  unfold move
  split <;> simp only [h,smul_neg]

theorem move_add (L x y : V F) (b : Bool) : move L b (x+y) = move L b x + move L b y := by
  cases b <;>
    simp only [move,mirror,Bool.false_eq_true,ite_false,ite_true,add_dotProduct,
      mul_add,add_div,add_smul] <;> abel

theorem move_zero (L : V F) (b : Bool) : move L b (0 : V F) = 0 := by
  simp only [move,mirror,zero_dotProduct,mul_zero,zero_div,zero_smul,sub_zero,neg_zero,ite_self]

theorem mirror_frame {e f n : V F} (a : Ortho e f n) {l : F} (nl : l ≠ 0) (u v : F) :
    mirror (l • e) (u • e + v • f) = (-u) • e + v • f := by
  have g : 2*((u • e + v • f) ⬝ᵥ l • e) / ((l • e) ⬝ᵥ l • e) * l = u+u := by
    simp only [dotProduct_smul,add_dotProduct,smul_dotProduct,smul_eq_mul,a.en,a.fe]
    field_simp
    ring
  rw [mirror,smul_smul,g,add_smul,neg_smul]
  abel

theorem move_frame {e f n : V F} (a : Ortho e f n) {l : F} (nl : l ≠ 0)
    {u v w z : F} {b : Bool} (h : (if b then -u else u) = w)
    (g : (if b then v else -v) = z) :
    move (l • e) b (u • e + v • f) = w • e + z • f := by
  rw [move,mirror_frame a nl,← h,← g]
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,neg_smul]; abel

theorem diff_move (D : Derivation ℤ F F) {L : V F} (h : diffV D L = 0)
    (b : Bool) (x : V F) : diffV D (move L b x) = move L b (diffV D x) := by
  have k : D 2 = 0 := by rw [show (2:F)=1+1 by ring,map_add,D.map_one_eq_zero,add_zero]
  have g : D (2*(x ⬝ᵥ L)/(L ⬝ᵥ L)) = 2*(diffV D x ⬝ᵥ L)/(L ⬝ᵥ L) := by
    rw [D.leibniz_div,D.leibniz,k,diffDot,h,dotProduct_zero,add_zero,
      constant_norm h,smul_zero,smul_zero,add_zero,sub_zero]
    simp only [smul_eq_mul]
    by_cases p : L ⬝ᵥ L = 0
    · simp [p]
    field_simp
  have r : diffV D (mirror L x) = mirror L (diffV D x) := by
    rw [mirror,mirror,diffV_sub,diffV_mul,h,g,smul_zero,zero_add]
  unfold move
  split <;> simp only [diffV_neg,r]

def Sym (L : V F) (b : Bool) (i j : Idx) (q : Q F) :=
  ∀ t, move L b (q t) = q (Equiv.swap i j t)

theorem Sym.vel {L : V F} {D : Derivation ℤ F F} {q v : Q F} {b : Bool} {i j : Idx}
    (s : Sym L b i j q) (h : diffV D L = 0) (f : ∀ t, diffV D (q t) = v t) :
    Sym L b i j v := by
  intro t
  rw [← f,← f,← diff_move _ h,s]

end Tilt
