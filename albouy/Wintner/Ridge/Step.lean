module

public import Ridge.Two

@[expose] public section
noncomputable section
namespace Ridge
open Set Filter Topology Polynomial

open Finset
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {X Y Z K : ι → ℝ} {s r : ℝ} {a b c d i j u v : ι}


omit [Fintype ι] in
lemma Hit.delta {t : ℝ} (u : Hit X Y Z t s i j) (r : ℝ) :
    layer X Z r j - layer X Z r i = (t-r)*(Z j-Z i) := by
  unfold layer
  linear_combination -u.line

omit [Fintype ι] in
lemma Two.reach (T : Two Y Z (layer X Z r) a b c d) (f : Chart X Y Z)
    (z : ∀ k,Y k≠0)
    (l : layer X Z r i=layer X Z r a) (g : layer X Z r j=layer X Z r c)
    (h : Y i≠Y j) (k : Z i≠Z j) (y : layer X Z r u=layer X Z r a) :
    ∃ v, layer X Z r v=layer X Z r c ∧ Z v-Z u=Z j-Z i := by
  obtain ⟨v,b₁,_⟩ := f.seek (hit (X:=X) h k) u (z u)
  let t := (X i-X j)/(Z i-Z j)
  have w := (hit (X:=X) h k).delta r
  have m := b₁.delta r
  have p : t-r≠0 := left_ne_zero_of_mul (show (t-r)*(Z j-Z i)≠0 by
    unfold t; rw [←w,l,g];exact sub_ne_zero.mpr T.diff.symm)
  have n : layer X Z r v≠layer X Z r a := by
    intro e
    have h := mul_ne_zero p (sub_ne_zero.mpr b₁.side.symm)
    exact h (by rw [show t=(X i-X j)/(Z i-Z j) from rfl,←m,e,y,sub_self])
  have q := (T.covers v).resolve_left n
  refine ⟨v,q,mul_left_cancel₀ p ?_⟩
  unfold t; rw [←m,←w,q,y,l,g]

end Ridge
