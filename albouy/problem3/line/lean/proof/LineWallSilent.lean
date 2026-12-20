import LineWallTest

/-! Extract a coefficient without assuming a series expansion or a rational trace for the correcting expression. -/
namespace Three.LineWall
noncomputable section
open Filter Topology ZPlane LogPole LineValue
variable {K E : Type*} [Field K] [Field E] {P : Point K E}
variable {H : E → E} {x y z W p q α μ L r : E} {a b c d e f : K} {k n : ℕ}

/-- A sum of a logarithmic derivative H y and a term in the maximal ideal.
The word derivative here refers to H = z d/dz, with y arbitrary. -/
def Silent (P : Point K E) (H : E → E) (x : E) : Prop :=
  ∃ y : E, Value P (x - H y) 0

theorem Silent.add (g : Law H) (r : Silent P H x) (s : Silent P H y) :
    Silent P H (x+y) := by
  obtain ⟨t,i⟩ := r
  obtain ⟨u,j⟩ := s
  refine ⟨t+u,?_⟩
  rw [g.add,add_sub_add_comm]
  simpa only [zero_add] using i.add j

theorem Silent.sub (g : Law H) (r : Silent P H x) (s : Silent P H y) :
    Silent P H (x-y) := by
  obtain ⟨t,i⟩ := r
  obtain ⟨u,j⟩ := s
  refine ⟨t-u,?_⟩
  rw [g.sub,sub_sub_sub_comm]
  simpa only [sub_zero] using i.sub j

theorem Silent.pure (g : Law H) (h : Value P x 0) : Silent P H x := by
  exact ⟨0,by simpa only [g.zero,sub_zero]⟩

theorem Silent.sum {ι : Type} (g : Law H) (A : Finset ι) {f : ι → E}
    (r : ∀ i, Silent P H (f i)) : Silent P H (∑ i ∈ A, f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact Silent.pure g P.zero
  | @insert i A h k => rw [Finset.sum_insert h];exact (r i).add g k

theorem Silent.read (l : At P H z) (i : Silent P H x) (v : Value P x a) : a = 0 := by
  obtain ⟨y,d⟩ := i
  have j := v.sub d
  rw [sub_sub_cancel,sub_zero] at j
  exact l.test y a j

theorem At.zpow (l : At P H z) (i : ℕ) : H (z^i)=(i:E)*z^i := by
  cases i with
  | zero => rw [pow_zero,l.law.one];simp
  | succ i => rw [powerD l.law,l.hz,pow_succ,Nat.cast_succ,mul_assoc]

theorem At.fraction (l : At P H z) (x : E) (k : ℕ) :
    H (x/z^k)=(H x-(k:E)*x)/z^k := by
  rw [div_eq_mul_inv, prodD l.law, LineResidue.inv l.law (pow_ne_zero _ l.nz),l.zpow]
  field_simp [l.nz]
  ring

end
end Three.LineWall
