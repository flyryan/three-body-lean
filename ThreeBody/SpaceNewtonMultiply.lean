module

public import ThreeBody.SpaceNewtonSplit

/-! # One exact integer multiplication implements a full polynomial product -/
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

lemma recover (hk : 0 < k) (ha : 2*cost p < 2^k) (hn : p.length ≤ n) :
    unpackAux k n p.length (evalInt (2^k) p) = p := by
  induction n generalizing p with
  | zero =>
    have : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst p
    rfl
  | succ n ih =>
    by_cases hl : p.length ≤ 1
    · match p with
      | [] => simp [unpackAux]
      | [a] => simp [unpackAux,evalInt]
      | _::_::_ => simp at hl
    let m := p.length / 2
    have hm : 0 < m := by unfold m; omega
    have ht : m ≤ p.length := by unfold m; omega
    have hs := high_cut hk ha hm ht
    have hc := cost_cut p m
    have hl₁ : (p.take m).length ≤ n := by rw [List.length_take]; unfold m; omega
    have hl₂ : (p.drop m).length ≤ n := by rw [List.length_drop]; unfold m; omega
    have h₁ := ih (by omega) hl₁
    have h₂ := ih (by omega) hl₂
    rw [List.length_take,min_eq_left ht] at h₁
    rw [List.length_drop] at h₂
    have hx : evalInt (2^k) p - (evalInt (2^k) (p.drop m) <<< (k*m)) =
        evalInt (2^k) (p.take m) := by
      rw [Int.shiftLeft_eq,pow_mul,eval_cut (2^k) p m ht,add_sub_cancel_right]
    rw [unpackAux,ite_eq_right (by omega),ite_eq_right (by omega)]
    dsimp only
    rw [hs,hx,h₁,h₂,List.take_append_drop]

def stride (p q : Coeff) := (cost p * cost q).log2 + 2

/-- Signed Kronecker substitution. Multiplication is exact, including all
cancellations in a small residual. No hypotheses on the input lists. -/
@[noinline] def mulZ (p q : Coeff) : Coeff :=
  if p.length = 0 then [] else
  let k := stride p q
  let n := p.length + (q.length - 1)
  let x := packAux k p.length p
  let y := packAux k q.length q
  unpackAux k n n (x*y)

lemma mulZ_eq (p q : Coeff) : mulZ p q = convolution p q := by
  cases p with
  | nil => simp [mulZ,convolution]
  | cons x p =>
    have hp : 2 * cost (convolution (x::p) q) < 2^(stride (x::p) q) := by
      rw [stride,show (cost (x::p)*cost q).log2+2 =
        (cost (x::p)*cost q).log2+1+1 from rfl,pow_succ]
      have h : cost (x::p)*cost q < 2^((cost (x::p)*cost q).log2+1) :=
        Nat.lt_log2_self
      have := cost_mul (x::p) q
      omega
    have he : (x::p).length + (q.length-1) = (convolution (x::p) q).length := by
      rw [convolution_length,List.length_cons]
      omega
    rw [mulZ,ite_eq_right (by simp)]
    dsimp only
    rw [pack_eq _ le_rfl,pack_eq _ le_rfl,←eval_mul,he]
    exact recover (by unfold stride; omega) hp le_rfl

theorem mulZ_ev (p q : Coeff) (x : ℝ) : ev (mulZ p q) x = ev p x * ev q x := by
  rw [mulZ_eq,convolution_ev]

end Newton

end ThreeBody.Space
