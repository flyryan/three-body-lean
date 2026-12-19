module

public import Ridge.Layer

@[expose] public section
noncomputable section
namespace Ridge
open Set Filter Topology Polynomial

open Finset
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {X Y Z K : ι → ℝ} {s r : ℝ} {a b c d i j u v : ι}


/- Extremal edges with common lower and upper heights and matching
Z orientation must be on the same line in projection. -/
omit [Fintype ι] in
lemma Peak.align (p : Peak X Y Z r s) (u : Hit X Y Z r s a b) (v : Hit X Y Z r s i j)
    (e : Y a=Y i) (f : Y b=Y j) (x : Z b-Z a=s*|Y b-Y a|) (y : Z j-Z i=s*|Y j-Y i|) :
    layer X Z r a=layer X Z r i := by
  have l : Y i≠Y b := e ▸ u.height
  have k : Y a≠Y j := f ▸ u.height
  have d := p.slope l
  have g := p.slope k
  have h : Z b-Z i=s*|Y b-Y i| ∧ Z j-Z a=s*|Y j-Y a| := by
    simp only [e,f] at d g x ⊢
    constructor <;> linarith
  refine le_antisymm ((le_of_eq u.constant).trans (p.along' l h.1)) ?_
  exact (le_of_eq v.constant).trans (p.along' k h.2)

structure Bridge (X Y Z : ι → ℝ) (r s : ℝ) (a b : ι) : Prop extends Hit X Y Z r s a b where
  lo : Y a < 0
  hi : 0 < Y b

omit [Fintype ι] in
lemma Peak.ends (p : Peak X Y Z r s) (u : Bridge X Y Z r s a b) (v : Bridge X Y Z r s i j)
    (k : layer X Z r a≠layer X Z r i) : Y a=Y i ∧ Y b=Y j := by
  have l := u.toHit.constant
  have m := v.toHit.constant
  constructor
  · rcases lt_trichotomy (Y a) (Y i) with t|t|t
    · exact False.elim (k (p.cut u.toHit t (v.lo.trans u.hi)))
    · exact t
    exact False.elim (k (p.cut v.toHit t (u.lo.trans v.hi)).symm)
  rcases lt_trichotomy (Y b) (Y j) with t|t|t
  · exact False.elim (k (l.trans (p.cut v.toHit (v.lo.trans u.hi) t).symm))
  · exact t
  exact False.elim (k ((p.cut u.toHit (u.lo.trans v.hi) t).trans m.symm))

omit [Fintype ι] in
lemma Peak.same (p : Peak X Y Z r s) (u : Bridge X Y Z r s a b) (v : Bridge X Y Z r s i j)
    (k : (Z a < Z b ↔ Z i < Z j)) : layer X Z r a = layer X Z r i := by
  by_contra n
  obtain ⟨l,m⟩ := p.ends u v n
  rcases u.side.lt_or_gt with t|t
  · exact n (p.align u.toHit v.toHit l m (by rw [←u.toHit.flip.rate,abs_of_pos (sub_pos.mpr t)])
      (by rw [←v.toHit.flip.rate,abs_of_pos (sub_pos.mpr (k.mp t))]))
  have h := lt_of_le_of_ne (le_of_not_gt (mt k.mpr t.not_gt)) v.side.symm
  have b₁ := p.align u.toHit.flip v.toHit.flip m l
    (by rw [←u.rate,abs_of_pos (sub_pos.mpr t)]) (by rw [←v.rate,abs_of_pos (sub_pos.mpr h)])
  exact n (u.toHit.constant.trans (b₁.trans v.toHit.constant.symm))

end Ridge
