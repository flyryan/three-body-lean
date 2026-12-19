import UmbilicCubic

/-! A genuine cubic pole can only cancel at a second vanishing
distance. All calculations involving the prime are denominator free. -/
namespace Three.Umbilic
noncomputable section
open Pole

variable {E : Type} [Field E] {c : ℝ →+* E} {D : E → E}
  {m : Model E} {a : V E} {A B : E} {i j k : I} {R : Subring E} {Q : Ideal R}

namespace Site
variable (q : Site m D i Q) (s : Slice c m D a) (g : m.Geometry c)
include q s g

omit q in
lemma fixed_gap (j) : D (m.gap a j)=0 := by
  rw [Model.gap,s.dir.law.sub,s.offset,prodD s.dir.law,s.size,
    applied s.dir.law s.fixed (g.lp j _ s.dir),zero_mul,mul_zero,zero_add,sub_zero]

lemma regular_term (b : D B=0) (j) : m.term a B j∈R :=
  R.add_mem
    (R.mul_mem (R.mul_mem (q.base _ (g.ll j _ s.dir)) (q.base _ (g.lk j _ s.dir)))
      (q.base _ (fixed_gap s g j)))
    (R.mul_mem (q.base _ b) (R.mul_mem (q.base _ (g.lk j _ s.dir)) (R.pow_mem (q.roots j) _)))

variable [LinearOrder E] [IsStrictOrderedRing E] (p : m.Positive)
include p

lemma leading (b : D B=0) (t : Vanish Q (m.term a B i)) : m.gap a i=0 := by
  have u := t.sub (((q.zero.power 1).lmul (q.base _ (g.lk i _ s.dir))).lmul (q.base _ b))
  rw [Model.term,add_sub_cancel_right] at u
  have y : D (m.L i*m.k i*m.gap a i)=0 := by
    rw [prodD s.dir.law,prodD s.dir.law,g.ll i _ s.dir,g.lk i _ s.dir,fixed_gap s g,
      zero_mul,mul_zero,zero_add,zero_mul,mul_zero,zero_add]
  exact (mul_eq_zero.mp (q.faithful s.dir.law u y)).resolve_left
    (mul_ne_zero (p.coeff _).ne' (p.coupling _).ne')

lemma over (j₁ : j≠i) (k₁ : k≠i) (k₂ : k≠j)
    (r : D A=0) (b : D B=0) (t : m.Balance a A B) :
    Vanish Q (m.term a B i * m.r j^3 * m.r k^3) := by
  have e := t
  rw [Model.Balance,permute _ j₁ k₁ k₂] at e
  have h₁ := (p.length i).ne'
  have h₂ := (p.length j).ne'
  have h₃ := (p.length k).ne'
  field_simp at e
  have l (j) := R.pow_mem (q.roots j) 3
  have u := q.zero.power 2
  have w := (((u.mul (l j)).mul (l k)).lmul (q.base _ r)).sub
    (((u.mul (l k)).lmul (q.regular_term s g b j)).add ((u.mul (l j)).lmul (q.regular_term s g b k)))
  convert w using 1
  linear_combination e

theorem pole (r : D A=0) (b : D B=0) (t : m.Balance a A B)
    (n : m.gap a i≠0) : ∃ j, j≠i ∧ Vanish Q (m.r j) := by
  obtain ⟨j,k,h,u,v⟩ := RealPhase.Data.axes i
  have w := q.over s g p h u v r b t
  have l (j) := R.pow_mem (q.roots j) 3
  have y {j} (z : Vanish Q (m.r j^3)) : Vanish Q (m.r j) := by
    rw [Vanish.mem (q.roots _)]
    apply q.prime.mem_of_pow_mem (n:=3)
    exact (Vanish.mem (l _)).mp z
  rcases w.split q.prime (R.mul_mem (q.regular_term s g b i) (l _)) (l _) with e|e
  · have o := e.split q.prime (q.regular_term s g b i) (l _)
    exact ⟨j,h,y (o.resolve_left (fun w => n (q.leading s g p b w)))⟩
  exact ⟨k,u,y e⟩

end Site
end
end Three.Umbilic
