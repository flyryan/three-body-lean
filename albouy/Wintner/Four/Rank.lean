module

public import Four.Rigidity

/-! The rank-one acceleration forced by a rotating rigid shape is
incompatible with attractive pair forces acting in two independent directions. -/
@[expose] public section
noncomputable section
namespace Four
open Tilt
open scoped Matrix
variable {F ι : Type} [Field F] {D : Derivation ℤ F F} {e f n z : V F}
  {r a b c : F} {q : Row ι F} {m : ι → F}

theorem Rates.rank (s : Rates D e f n a b c) (dr : D r = 0) (za : a = 0) :
    let z := c • e - b • f
    two D r e ⬝ᵥ z = 0 ∧ two D r f ⬝ᵥ z = 0 := by
  have t := s.frame
  dsimp only
  rw [s.left,s.right]
  simp only [diag,side,add_dotProduct,smul_dotProduct,dotProduct_sub,dotProduct_smul,
    t.en,t.fn,t.ef,t.fe,t.ne,t.nf,smul_eq_mul,mul_zero,za,dr,neg_zero,map_zero]
  constructor <;> ring

variable [LinearOrder F] [IsStrictOrderedRing F]

theorem Shape.kill (t : Shape D q r e f n) (w : Wide q)
    (h : ∀ i j, (q j-q i) ⬝ᵥ z = 0) : e ⬝ᵥ z = 0 ∧ f ⬝ᵥ z = 0 := by
  obtain ⟨i,j,k,g⟩ := w
  obtain ⟨a,_,b,_,p⟩ := (t.constant i j).decode t.pos.ne'
  obtain ⟨c,_,d,_,u⟩ := (t.constant i k).decode t.pos.ne'
  rw [p,u,chart_cross] at g
  have ne : a*d-b*c ≠ 0 := fun e => g (by rw [e,zero_smul])
  have nz := mul_ne_zero ne t.pos.ne'
  have v : ∀ y : F, (a*d-b*c)*r*y=0 → y=0 := fun _ he => (mul_eq_zero.mp he).resolve_left nz
  have p' := h i j
  have u' := h i k
  rw [p] at p'
  rw [u] at u'
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul] at p' u'
  constructor
  · apply v
    linear_combination d*p' - b*u'
  apply v
  linear_combination a*u' - c*p'

theorem Shape.full_rank [Fintype ι] [Roots F] (t : Shape D q r e f n) (s : Flow D q m)
    (w : Wide q) (p : two D r e ⬝ᵥ z = 0) (u : two D r f ⬝ᵥ z = 0) :
    e ⬝ᵥ z = 0 ∧ f ⬝ᵥ z = 0 := by
  apply t.kill w
  apply s.no_null
  intro i j
  obtain ⟨a,ha,b,hb,g⟩ := (t.constant i j).decode t.pos.ne'
  have eq := congrArg (fun y => y ⬝ᵥ z) (pair_accel s ha hb g)
  simp only [add_dotProduct,smul_dotProduct,p,u,mul_zero,add_zero,smul_eq_mul] at eq
  exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ t.pos.ne')

theorem Shape.normal [Fintype ι] [Roots F] (t : Shape D q r e f n) (s : Flow D q m)
    (w : Wide q) : diffV D n = 0 := by
  obtain ⟨a,b,c,k⟩ := get_rates D t.frame
  suffices b^2+c^2 = 0 by
    have hb : b = 0 := by nlinarith [sq_nonneg c]
    have hc : c = 0 := by nlinarith [sq_nonneg b]
    rw [k.dn,hb,hc,neg_zero,zero_smul,zero_smul,add_zero]
  by_contra h
  obtain ⟨g,u⟩ := t.panels s w
  obtain ⟨x,y,d₁,d₂⟩ := k.coefficients t.pos.ne' g u
  obtain ⟨dr,za⟩ := algebra t.pos.ne' h x y d₁ d₂
  have e₀ := k.rank dr za
  have v := t.full_rank s w e₀.1 e₀.2
  simp only [dotProduct_sub,dotProduct_smul,t.frame.en,t.frame.ef,t.frame.fe,t.frame.fn,
    smul_eq_mul,mul_zero,mul_one,zero_sub,sub_zero,neg_eq_zero] at v
  exact h (by rw [v.1,v.2];ring)

end Four
