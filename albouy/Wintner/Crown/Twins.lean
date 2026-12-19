module

public import Crown.Anchor

@[expose] public section
noncomputable section
namespace Crown
open Set Filter Topology Polynomial

open Finset Ridge
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {X Y Z K m : ι → ℝ} {s r t w : ℝ} {a b c d i j k : ι}
local notation "L" => layer X Z r


variable {F : ℝ→ℝ→ℝ→ℝ}

structure Opp (X Y Z : ι→ℝ) (i j : ι) : Prop where
  east : X j=X i
  north : Y j= - Y i
  same : Z j=Z i

structure Twin (X Y Z m : ι→ℝ) (i j : ι) : Prop extends Opp X Y Z i j where
  eq : m j=m i

def matched (X Y Z m : ι→ℝ) (i : ι) : Prop := ∃ j,Twin X Y Z m i j

def atom (X Y Z : ι→ℝ) (F : ℝ→ℝ→ℝ→ℝ) (r s : ℝ) (a i : ι) : ℝ :=
  if Hit X Y Z r s a i then F (X i-X a) (Y i-Y a) (Z i-Z a) else 0

def shell (X Y Z m : ι→ℝ) (F : ℝ→ℝ→ℝ→ℝ) (r s : ℝ) (a : ι) : ℝ :=
  ∑ i, m i * atom X Y Z F r s a i

structure Test (X Y Z m : ι→ℝ) (F : ℝ→ℝ→ℝ→ℝ) : Prop where
  support : ∀ i,m i=0 → matched X Y Z m i
  odd : ∀ x y z,F x (-y) z= -F x y z
  live : ∀ x y z,y≠0 → z≠0 → F x y z≠0
  balance : ∀ ⦃i j⦄,Twin X Y Z m i j → ∀ r s,
    shell X Y Z m F r s i+shell X Y Z m F r s j=0

omit [Fintype ι] in
lemma Opp.rev (p : Opp X Y Z i j) : Opp X Y Z j i :=
  ⟨p.east.symm,by rw [p.north,neg_neg],p.same.symm⟩
omit [Fintype ι] in
lemma Twin.rev (p : Twin X Y Z m i j) : Twin X Y Z m j i :=
  ⟨p.toOpp.rev,p.eq.symm⟩
omit [Fintype ι] in
lemma origin (g : Y a=0) : Twin X Y Z m a a :=
  ⟨⟨rfl,by rw [g,neg_zero],rfl⟩,rfl⟩

omit [Fintype ι] in
lemma Opp.hit (p : Opp X Y Z a b) (q : Opp X Y Z i j)
    (z : Hit X Y Z r s a i) : Hit X Y Z r s b j := by
  refine ⟨by rw [p.north,q.north];exact fun e=>z.height (neg_injective e),
    by rw [p.same,q.same];exact z.side,by rw [p.east,q.east,p.same,q.same,z.line],?_⟩
  rw [p.same,q.same,p.north,q.north,neg_sub_neg,abs_sub_comm (Y i),z.rate]

lemma Test.flip (h : Test X Y Z m F) (p : Opp X Y Z a b) (q : Opp X Y Z i j) (r s : ℝ) :
    atom X Y Z F r s b j= -atom X Y Z F r s a i := by
  have e : Hit X Y Z r s b j ↔ Hit X Y Z r s a i := ⟨p.rev.hit q.rev,p.hit q⟩
  rw [atom,atom,e]
  split
  · rw [q.east,p.east,q.north,p.north,q.same,p.same,neg_sub_neg,←neg_sub (Y i) (Y a),h.odd]
  rw [neg_zero]

lemma Test.alive (h : Test X Y Z m F) (p : Hit X Y Z r s a i) :
    atom X Y Z F r s a i≠0 := by
  rw [atom,ite_eq_left p]
  exact h.live _ _ _ (sub_ne_zero.mpr p.height.symm) (sub_ne_zero.mpr p.side.symm)

end Crown
