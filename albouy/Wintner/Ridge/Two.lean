module

public import Ridge.Extreme

@[expose] public section
noncomputable section
namespace Ridge
open Set Filter Topology Polynomial

open Finset
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {X Y Z K : ι → ℝ} {s r : ℝ} {a b c d i j u v : ι}


/-- Two distinct layers. Each contains sites at both of the same
two heights. All labels belong to their union. -/
structure Two (Y Z K : ι → ℝ) (a b c d : ι) : Prop where
  ab : K a=K b
  cd : K c=K d
  low : Y a=Y c
  high : Y b=Y d
  apart : Y a≠Y b
  first : Z a≠Z b
  second : Z c≠Z d
  diff : K a≠K c
  covers : ∀ i,K i=K a ∨ K i=K c

omit [Fintype ι] in
lemma Two.flip (t : Two Y Z K a b c d) : Two Y Z K c d a b :=
  ⟨t.cd,t.ab,t.low.symm,t.high.symm,by rw [←t.low,←t.high]; exact t.apart,
    t.second,t.first,t.diff.symm,fun i => (t.covers i).symm⟩

lemma Chart.partition (f : Chart X Y Z) (p : Peak X Y Z r s) (z : ∀ k,Y k≠0) :
    ∃ a b c d,Two Y Z (layer X Z r) a b c d := by
  obtain ⟨i,j,l⟩ := f.two r
  obtain ⟨a,b,A,e⟩ := f.cross p z i
  obtain ⟨c,d,B,g⟩ := f.cross p z j
  have h : layer X Z r a≠layer X Z r c := by rwa [e,g]
  obtain ⟨v,w⟩ := p.ends A B h
  refine ⟨a,b,c,d,A.toHit.constant,B.toHit.constant,v,w,A.height,A.side,B.side,h,?_⟩
  intro i
  obtain ⟨l,k,C,y⟩ := f.cross p z i
  rw [←y]
  by_cases s : Z l<Z k ↔ Z a<Z b
  · exact Or.inl (p.same C A s)
  have n : ¬(Z a<Z b ↔ Z c<Z d) := fun r => h (p.same A B r)
  exact Or.inr (p.same C B (by tauto))

end Ridge
