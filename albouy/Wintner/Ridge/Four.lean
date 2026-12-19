module

public import Ridge.Uniform
public import Ridge.Peak

@[expose] public section
noncomputable section
namespace Ridge
open Set Filter Topology Polynomial

open Finset
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {X Y Z K : ι → ℝ} {s r : ℝ} {a b c d i j u v : ι}


omit [Fintype ι] in
lemma Two.only (t : Two Y Z (layer X Z r) a b c d) (f : Chart X Y Z)
    {s : ℝ} (q : Cross Y Z (layer X Z r) a c s)
    (w : layer X Z r i=layer X Z r a) : i=a ∨ i=b := by
  have h : Y i=Y c ∨ Y i=Y d := by
    by_contra! n
    exact t.second (by linarith [q w rfl n.1,q w t.cd.symm n.2])
  have k : Y c≠Y d := by rw [←t.low,←t.high]; exact t.apart
  rcases h with e|e
  · have e' := e.trans t.low.symm
    have y : Z i=Z a := by
      linarith [q w t.cd.symm (e.symm ▸ k),q (i:=a) rfl t.cd.symm (t.low.symm ▸ k)]
    exact Or.inl (f.unique _ _ (by unfold layer at w;rw [y] at w;linarith) e')
  have e' := e.trans t.high.symm
  have y : Z i=Z b := by
    linarith [q w (j:=c) rfl (e.symm ▸ k.symm),q t.ab.symm (j:=c) rfl (t.high.symm ▸ k.symm)]
  have v := w.trans t.ab
  exact Or.inr (f.unique _ _ (by unfold layer at v;rw [y] at v;linarith) e')

theorem Chart.four (f : Chart X Y Z) (z : ∀ i,Y i≠0) : Fintype.card ι≤4 := by
  obtain ⟨r,s,p⟩ := Ridge.choose f
  obtain ⟨a,b,c,d,t⟩ := f.partition p z
  obtain ⟨δ,q⟩ := t.uniform f z
  have onto : Function.Surjective ![a,b,c,d] := by
    intro i
    rcases t.covers i with w|w
    · rcases t.only f q w with rfl|rfl
      · exact ⟨0,rfl⟩
      exact ⟨1,rfl⟩
    rcases t.flip.only f q.rev w with rfl|rfl
    · exact ⟨2,rfl⟩
    exact ⟨3,rfl⟩
  simpa using Fintype.card_le_of_surjective _ onto

end Ridge
