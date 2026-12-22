import DoubleCode

/-! Primality of the comparison ideal, including the free clock.
Use the independent-block theorem at each specialization of the clock. -/
namespace Three.DoubleProduct
noncomputable section
open RealPhase FastHead MvPolynomial DoubleCode
open FastGrid (Block On)
variable {S : Set Snapshot} {m : Data}

def laws (S : Set Snapshot) : Ideal Code where
  carrier := {f | ∀ t r,On S r → Sampled.point t r f=0}
  zero_mem' _ _ _ := map_zero _
  add_mem' h k t r u := by rw [map_add,h t r u,k t r u,add_zero]
  smul_mem' a f h t r u := by rw [smul_eq_mul,map_mul,h t r u,mul_zero]

def specialize (t : ℝ) : Code →+* Code :=
  eval₂Hom C fun j => j.elim (C t) (fun i => X (some i))

def watch (r : Block 2) : Code →+* Polynomial ℝ :=
  eval₂Hom Polynomial.C fun j => j.elim Polynomial.X
    (fun x => Polynomial.C (RealPhase.observe (relative (r x.1)) (symbols x.2)))

lemma at_date (t : ℝ) (r : Block 2) (f : Code) :
    FastGrid.value r (specialize t f)=Sampled.point t r f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [specialize,eval₂Hom_C,FastGrid.literal,Sampled.point,eval_C]
  | add a b h u => rw [map_add,map_add,h,u,map_add]
  | mul_X a j h =>
    rw [map_mul,map_mul,h,map_mul,specialize,eval₂Hom_X']
    cases j <;> simp [FastGrid.value,Sampled.point,Sampled.mark]

lemma at_block (t : ℝ) (r : Block 2) (f : Code) :
    Polynomial.eval t (watch r f)=Sampled.point t r f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [watch,eval₂Hom_C,Polynomial.eval_C,Sampled.point,eval_C]
  | add a b h u => rw [map_add,Polynomial.eval_add,h,u,map_add]
  | mul_X a j h =>
    rw [map_mul,Polynomial.eval_mul,h,map_mul,watch,eval₂Hom_X']
    cases j <;> simp [Sampled.point,Sampled.mark]

lemma cross (H : Region m S) {f g : Code} (h : f*g∈laws S)
    {x y : Block 2} (a : On S x) (b : On S y) : watch x f*watch y g=0 := by
  apply Polynomial.funext
  intro t
  have u : FastGrid.Vanishes S (specialize t f*specialize t g) := by
    intro r k
    rw [←map_mul,at_date]
    exact h t r k
  rw [Polynomial.eval_mul,Polynomial.eval_zero]
  rcases region_product H u with z|z
  · rw [at_block,←at_date,z x a,zero_mul]
  rw [at_block t y,←at_date,z y b,mul_zero]

theorem prime (H : Region m S) (e : S.Nonempty) : (laws S).IsPrime := by
  obtain ⟨z,hz⟩ := e
  refine Ideal.isPrime_iff.mpr ⟨(Ideal.ne_top_iff_one _).mpr (fun h =>
    one_ne_zero ((map_one _).symm.trans (h 0 (fun _ => z) (fun _ => hz)))),?_⟩
  intro f g h
  by_cases p : f∈laws S
  · exact Or.inl p
  change ¬∀ t r,On S r → Sampled.point t r f=0 at p
  push Not at p
  obtain ⟨s,x,a,u⟩ := p
  have n : watch x f≠0 := by
    intro k
    exact u (by rw [←at_block,k,Polynomial.eval_zero])
  right
  intro t y b
  rw [←at_block,(mul_eq_zero.mp (cross H h a b)).resolve_left n,Polynomial.eval_zero]

end
end Three.DoubleProduct
