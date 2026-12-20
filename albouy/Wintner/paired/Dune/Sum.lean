module

public import Dune.Labels

@[expose] public section
noncomputable section
namespace Dune
open Set Filter Topology Four Tilt Harbor Ferry Brine
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
variable {n₀ n₁ : ℕ} {l r₀ r₁ : ℝ→ℝ}
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {D P Q R E : V ℝ} {l₁ l₂ : ℝ}
variable {k h₀ : ι} {e g₀ : Stern.Edge}
variable [Fintype ι]
namespace Quad
variable (g:Quad u o i j k)
include g

lemma unique_j : cluster u j={j} := by
  ext h;rw [inside,Finset.mem_singleton]
  exact ⟨g.only_j,fun e=>congrArg u e⟩

lemma unique_mean (a:0<m j) (T:Row ι ℝ) : mean m u j T=T j := by
  simp only [mean,mass,g.unique_j,Finset.sum_singleton]
  exact inv_smul_smul₀ a.ne' _

lemma two_mean (m:ι→ℝ) (T:Row ι ℝ) : mean m u o T=(m o+m i)⁻¹ • (m o • T o + m i • T i) := by
  simp only [mean,mass,g.pair.two,Finset.sum_insert (Finset.notMem_singleton.mpr g.apart),
    Finset.sum_singleton]

lemma outside : (cluster u o)ᶜ={j,k} := by
  ext l;rw [Finset.mem_compl,inside,Finset.mem_insert,Finset.mem_singleton]
  rcases g.all l with r|r|r|r
  · rw [r];simp [g.oj,g.swap.oj]
  · rw [r];simp [g.same,g.ij,g.swap.ij]
  · rw [r];simp [g.jo]
  · rw [r];simp [g.swap.jo]

lemma members : (Finset.univ:Finset ι)={o,i,j,k}:=by
  ext l;simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
  exact g.all l

lemma sum {A:Type} [AddCommMonoid A] (f:ι→A) : ∑ l,f l=f o+(f i+(f j+f k)):=by
  rw [g.members,Finset.sum_insert,Finset.sum_insert,Finset.sum_insert,Finset.sum_singleton]
  · simp [g.sep]
  · simp [g.ij,g.swap.ij]
  · simp [g.apart,g.oj,g.swap.oj]

lemma remote_eq (m:ι→ℝ) (T:Row ι ℝ) (l:ι) :
    remote m u o T l=toward m T l j+toward m T l k := by
  simp only [remote,g.outside,Finset.sum_insert (Finset.notMem_singleton.mpr g.sep),
    Finset.sum_singleton]

end Quad

end Dune
