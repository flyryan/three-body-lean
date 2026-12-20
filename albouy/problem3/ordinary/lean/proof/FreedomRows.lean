import FreedomMoves

/-! Linear observations of the two columns. A rank-two real
configuration supplies four such observations which separate
the four changes of basis. -/
namespace Three.RealPhase.Data.Freedom
noncomputable section
open MvPolynomial Restriction Symmetry

variable {J P : Ideal R}
lemma position_bound (p : P.IsPrime) : P.height≤6 := by
  have d : ringKrullDim R = 6 := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field]
    simp [Idx]
  have t := (Ideal.height_le_ringKrullDim_of_isPrime (I:=P)).trans d.le
  exact WithBot.coe_le_coe.mp t

def row (n : V ℝ) (v : V R) : R := (C ∘ n) ⋆₃ v

lemma pair_rows (x y n : V ℝ) :
    eval (pack x y) (row n Xd)=n ⋆₃ x ∧ eval (pack x y) (row n Yd)=n ⋆₃ y := by
  have e : eval (pack x y) ∘ (C ∘ n)=n := funext fun _ => eval_C _
  rw [row,row,map_dot,map_dot,e,
    show eval (pack x y) ∘ Xd=x from funext fun _ => eval_X _,
    show eval (pack x y) ∘ Yd=y from funext fun _ => eval_X _]
  exact ⟨rfl,rfl⟩

lemma duals {x y : V ℝ} (w : x ×₃ y≠0) :
    ∃ n m : V ℝ, n ⋆₃ x≠0 ∧ n ⋆₃ y=0 ∧ m ⋆₃ x=0 ∧ m ⋆₃ y≠0 := by
  refine ⟨y ×₃ (x ×₃ y),(x ×₃ y) ×₃ x,?_,cross_dot_l _ _,cross_dot_r _ _,?_⟩
  · rw [cycle_dot]
    rw [cycle_dot]
    exact (norm_positive w).ne'
  rw [cycle_dot]
  exact (norm_positive w).ne'

lemma rows {a b c d : ℝ} (h : Restriction.Holds J a b c d) :
    ∃ D : R → R, Law D ∧ Maintains D J ∧ (∀ t, D (C t)=0) ∧
     (∀ n, D (row n Xd)=C a*row n Xd+C b*row n Yd) ∧
     (∀ n, D (row n Yd)=C c*row n Xd+C d*row n Yd) := by
  obtain ⟨D,q,k,g,u,v⟩ := h
  have e (n : V ℝ) : D ∘ (C ∘ n)=0 := funext fun _ => k _
  have x : D ∘ Xd=(C a : R) • Xd+(C b : R) • Yd := funext u
  have y : D ∘ Yd=(C c : R) • Xd+(C d : R) • Yd := funext v
  refine ⟨D,q,g,k,fun n => ?_,fun n => ?_⟩
  · rw [row,dif_dot q,e,zero_dot,zero_add,x,dot_add,dot_mul,dot_mul];rfl
  rw [row,dif_dot q,e,zero_dot,zero_add,y,dot_add,dot_mul,dot_mul];rfl

lemma cut {D : R → R} {n : ℕ∞} (d : Law D) (p : P.IsPrime) (k : P.height≤n+1)
    (u : J≤P) (v : Maintains D J) {f} (e : f∈P) (b : D f∉P) :
    (core d P).IsPrime ∧ (core d P).height≤n ∧ J≤core d P := by
  have a := core_prime (C : ℝ →+* R) d p
  exact ⟨a,(ENat.add_le_add_iff_right (by simp)).mp
    ((Ideal.height_add_one_le_of_lt_of_isPrime (proper_core d e b)).trans k),maximal d u v⟩

lemma eigen {D : R → R} (d : Law D) {z : R} (b : D z=z) (k : z∈P) :
    z∈core d P := by
  intro i
  rwa [Function.iterate_fixed b]

end
end Three.RealPhase.Data.Freedom
