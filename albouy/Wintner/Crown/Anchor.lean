module

public import Crown.Meet

@[expose] public section
noncomputable section
namespace Crown
open Set Filter Topology Polynomial

open Finset Ridge
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {X Y Z K m : ι → ℝ} {s r t w : ℝ} {a b c d i j k : ι}
local notation "L" => layer X Z r


def First (Y Z K : ι → ℝ) (a : ι) :=
  ∀ j, Y j=0 → Z j ≤ Z a ∧ (Z j=Z a → K j ≤ K a)
def Last (Y Z K : ι → ℝ) (a : ι) :=
  ∀ j, Y j=0 → Z a ≤ Z j ∧ (Z j=Z a → K a ≤ K j)

omit [Fintype ι] in
lemma extremes (p : Peak X Y Z r s) (u : Hit X Y Z r s i j) (v : Y j=0) :
    First Y Z L j ∨ Last Y Z L j := by
  rcases u.orientation with t|t
  · left
    intro k y
    have h : Y i≠Y k := by rw [y,←v];exact u.height
    have d := p.slope h
    rw [y,←v,←t] at d
    refine ⟨by linarith,fun z=>?_⟩
    exact (p.along' h (by rw [z,y,←v,t])).trans (le_of_eq u.constant)
  · right
    intro k y
    have h : Y k≠Y i := by rw [y,←v];exact u.height.symm
    have d := p.slope h
    rw [y,←v,←t] at d
    refine ⟨by linarith,fun z=>?_⟩
    exact (le_of_eq u.constant.symm).trans (p.along' h (by rw [z,y,←v,t]))

omit [Fintype ι] in
lemma First.same (i : Y a=0) (j : Y b=0) (u : First Y Z K a)
    (v : First Y Z K b) : K a=K b := by
  have e := le_antisymm (u _ j).1 (v _ i).1
  exact le_antisymm ((v a i).2 e.symm) ((u b j).2 e)

omit [Fintype ι] in
lemma Last.same (i : Y a=0) (j : Y b=0) (u : Last Y Z K a)
    (v : Last Y Z K b) : K a=K b := by
  have e := le_antisymm (u _ j).1 (v _ i).1
  exact le_antisymm ((u b j).2 e.symm) ((v a i).2 e)

lemma marked (f : Chart X Y Z) (p : Peak X Y Z r s) (h : Y a=0) (v : Y i≠0) :
    ∃ j, Y j=0 ∧ L j=L i ∧ (First Y Z L j ∨ Last Y Z L j) := by
  obtain ⟨k,j,_,z,t,d⟩ := attach f p h v
  exact ⟨j,z,t.constant.symm.trans d,extremes p t z⟩

lemma anchor (f : Chart X Y Z) (p : Peak X Y Z r s) (h : Y a=0) (v : Y i≠0) :
    ∃ j, Y j=0 ∧ L j≠L i ∧ ∀ k,Y k≠0 → L k≠L j → L k=L i := by
  by_cases e : ∃ c,Y c≠0 ∧ L c≠L i
  · obtain ⟨c,l,q⟩ := e
    obtain ⟨j,b,w,t⟩ := marked f p h l
    obtain ⟨o,y,x,d⟩ := marked f p h v
    have r' : L j≠L o := by rwa [w,x]
    refine ⟨j,b,by rwa [w],fun k g n=>?_⟩
    obtain ⟨a',z,u,z'⟩ := marked f p h g
    have i' : L a'≠L j := by rwa [u]
    rw [←u,←x]
    rcases t with t|t <;> rcases d with d|d <;> rcases z' with z'|z'
    all_goals first
      | exact (r' (First.same b y t d)).elim
      | exact (r' (Last.same b y t d)).elim
      | exact (i' (First.same z b z' t)).elim
      | exact (i' (Last.same z b z' t)).elim
      | exact First.same z y z' d
      | exact Last.same z y z' d
  push Not at e
  obtain ⟨d,o,t⟩ := f.two r
  have g : ∃ j,L j≠L i := by
    by_cases z : L d=L i
    · exact ⟨o,by rw [←z];exact t.symm⟩
    exact ⟨d,z⟩
  obtain ⟨j,l⟩ := g
  exact ⟨j,by by_contra q;exact l (e j q),l,fun k w _=>e k w⟩

end Crown
