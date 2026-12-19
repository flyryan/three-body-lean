module

public import Crown.Sole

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

omit [Fintype ι] in
lemma radius_eq (p : Hit X Y Z r s a i) (q : Hit X Y Z r s b j)
    (g : Z b=Z a) (z : Z j=Z i) : |Y b-Y j|=|Y a-Y i| := by
  have t : s≠0 := by
    intro e
    exact (abs_ne_zero.mpr (sub_ne_zero.mpr p.side)) (by rw [p.rate,e,zero_mul])
  exact mul_left_cancel₀ t (by rw [←q.rate,←p.rate,g,z])

lemma Test.seen (h : Test X Y Z m F) (c : Chart X Y Z) (p : Twin X Y Z m a b)
    (q : Hit X Y Z r s a i) (u : Y i≠0) :
    check X Y Z F r s a b i≠0 := by
  by_cases e : Y a=0
  · have w := c.unique b a p.east (p.north.trans (by rw [e,neg_zero]))
    rw [check,w,←two_mul]
    exact mul_ne_zero (by norm_num) (h.alive q)
  have d : ¬Hit X Y Z r s b i := by
    intro j
    have g := radius_eq q j p.same rfl
    rw [p.north] at g
    have t := congrArg (fun v : ℝ=>v^2) g
    simp only [sq_abs] at t
    exact (mul_ne_zero e u) (by nlinarith)
  rw [check,show atom X Y Z F r s b i=0 by rw [atom,ite_eq_right d],add_zero]
  exact h.alive q

lemma Test.external (h : Test X Y Z m F) (c : Chart X Y Z)
    (u : Y i≠0) (y : Y a=0) (d : L a≠L i)
    (all : ∀ k,Y k≠0→L k≠L a→L k=L i) (z : Z i≠Z a) :
    matched X Y Z m i := by
  have j : Y a≠Y i := by rw [y]; exact u.symm
  have q := hit (X:=X) j z.symm
  have P : Twin X Y Z m a a := origin y
  refine h.sole c P (h.seen c P q u) ?_
  intro k _ n
  have b := n.elim id id
  let t := (X a-X i)/(Z a-Z i)
  have x : L i-L a=(t-r)*(Z i-Z a) := q.delta r
  have v : t-r≠0 := by
    intro g
    rw [g,zero_mul] at x
    exact d.symm (sub_eq_zero.mp x)
  have e : L k-L a=(t-r)*(Z k-Z a) := b.delta r
  have g := all k (by rw [←y];exact b.height.symm) (sub_ne_zero.mp
    (e.trans_ne (mul_ne_zero v (sub_ne_zero.mpr b.side.symm))))
  rw [g,x] at e
  have m₁ := (sub_left_inj.mp (mul_left_cancel₀ v e)).symm
  have l' : X k=X i := by unfold layer at g;rw [m₁] at g;linarith
  have r' := radius_eq q b rfl m₁
  rw [y,zero_sub,zero_sub,abs_neg,abs_neg] at r'
  rcases abs_eq_abs.mp r' with a|a
  · exact .inl (c.unique _ _ l' a)
  exact .inr ⟨l',a,m₁⟩

end Crown
