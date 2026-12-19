module

public import Four.Dependency

/-! A chord with no parallel partner forces equal mass-normalized
coefficients in every persistent affine dependency. -/
@[expose] public section
noncomputable section
namespace Four
open Tilt
open scoped Matrix
variable {F ι : Type} [Field F] {D : Derivation ℤ F F} {x y : V F}
  {a b c m : ι → F} {q : Row ι F} {i j : ι}

def Lone (q : Row ι F) (i j : ι) :=
  ∀ u v, u ≠ v → (q j - q i) ⨯₃ (q v - q u) = 0 → (u=i ∧ v=j) ∨ (u=j ∧ v=i)

def Change (D : Derivation ℤ F F) (q : Row ι F) :=
  ∀ x y a b, Chart D q x y a b → D (Bcoef x y) ≠ 0 ∨ D (Ccoef x y) ≠ 0

theorem Chart.base (s : Chart D q (q j - q i) y a b) :
    a j-a i = 1 ∧ b j-b i = 0 := by
  have d := s.repr j i
  have e : ((a j-a i)-1) • (q j-q i) + (b j-b i) • y = 0 := by
    rw [sub_smul,one_smul,sub_add_eq_add_sub,d.symm,sub_self]
  have z := independent s.free e
  exact ⟨sub_eq_zero.mp z.1,z.2⟩

variable [Fintype ι] [LinearOrder F] [IsStrictOrderedRing F] [Roots F]

theorem Depend.lone_chart (g : Depend D q c) (s : Flow D q m) (ch : Change D q)
    (t : Chart D q (q j - q i) y a b) (one : Lone q i j) :
    c i * m j = c j * m i := by
  classical
  have nj := free_left t.free
  have nij : i ≠ j := by rintro rfl; exact nj (sub_self _)
  let r (p : ι × ι) : F := if gap b p = 0 then c p.1*m p.2*gap a p *
       (len (q p.2 - q p.1) / len (q j - q i))⁻¹ ^ 3 else 0
  have h : ∑ p, r p = 0 := g.separate s t (ch _ _ _ _ t)
  have z : ∑ p ∈ ({(i,j),(j,i)} : Finset (ι × ι)), r p = 0 := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).trans h
    rintro ⟨u,v⟩ _ hout
    by_cases e : u=v
    · simp [r,gap,e]
    have hn : b v-b u ≠ 0 := by
      intro he
      rcases one u v e ((t.off u v).mpr he) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp at hout
    exact ite_eq_right hn
  rw [Finset.sum_pair (by simp [nij])] at z
  have hl := (len_pos nj).ne'
  have ha := t.base.1
  have hb := t.base.2
  have h' : b i-b j=0 := (neg_eq_zero.mp (by rw [neg_sub,hb]))
  have v : a i - a j = -1 := by rw [←ha,neg_sub]
  simp only [r,gap,hb,h',ite_true,ha,v,len_sub (q i) (q j),div_self hl,inv_one,one_pow,
    mul_one,mul_neg,←sub_eq_add_neg] at z
  exact sub_eq_zero.mp z

end Four
