module

public import Brine.Driven
public import Ferry.Answer

@[expose] public section
noncomputable section
namespace Skiff
open Set Filter Topology Four Tilt Harbor Ferry Brine
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
variable {n₀ n₁ : ℕ} {l r₀ r₁ : ℝ→ℝ}
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
def Grid (n : ℕ) (x : ℝ→V ℝ) : Prop := ∀ i,Track n (fun t=>x t i)
def Tops (x : ℝ→V ℝ) (z : V ps) : Prop := ∀ i,Read (fun t=>x t i) (z i)

lemma fixed (n : ℕ) (X : V ℝ) : Grid n (fun _=>X) := fun _=>track_const _ _

lemma grid_zero (l : Tendsto x atTop (𝓝 X)) : Grid 0 x :=
  fun i=>track_zero (tendsto_pi_nhds.mp l i)

namespace Grid
lemma down (a : Grid n₀ x) (k : n₁ ≤ n₀) : Grid n₁ x := fun i=>(a i).down k

lemma limit (a : Grid n₀ x) : ∃ X, Tendsto x atTop (𝓝 X) := by
  choose X h using fun i=>(a i).limit
  exact ⟨X,tendsto_pi_nhds.mpr h⟩

lemma congr (a : Grid n₀ x) (e : x =ᶠ[atTop] y) : Grid n₀ y :=
  fun i=>(a i).congr (e.mono fun _ h=>congrFun h i)

lemma add (a : Grid n₀ x) (b : Grid n₀ y) : Grid n₀ (fun t=>x t+y t) :=
  fun i=>(a i).add (b i)

lemma sub (a : Grid n₀ x) (b : Grid n₀ y) : Grid n₀ (fun t=>x t-y t) :=
  fun i=>(a i).sub (b i)

lemma smul (a : Grid n₀ x) (b : Track n₀ r) : Grid n₀ (fun t=>r t • x t) :=
  fun i=>b.mul (a i)

lemma dot (a : Grid n₀ x) (b : Grid n₀ y) : Track n₀ (fun t=>x t ⬝ᵥ y t) :=
  track_sum _ fun i _=>(a i).mul (b i)

lemma cross (a : Grid n₀ x) (b : Grid n₀ y) : Grid n₀ (fun t=>x t ⨯₃ y t) := by
  intro i
  have u (i j : Idx) := ((a i).mul (b j)).sub ((a j).mul (b i))
  fin_cases i
  · exact u 1 2
  · exact u 2 0
  · exact u 0 1

lemma distance (a : Grid n₀ x) (b : Tendsto x atTop (𝓝 X)) (c : X≠0) :
    Track n₀ (fun t=>len (x t)) :=
  by simpa only [len,root_real] using (a.dot a).root (limit_dot b b) (dot_pos c)

lemma total {D : ι→ℝ→V ℝ} (s : Finset ι)
    (a : ∀ i∈s,Grid n₀ (D i)) : Grid n₀ (fun t=>∑ i∈s,D i t) := by
  intro k
  simp only [Finset.sum_apply]
  exact track_sum s fun i b=>a i b k
end Grid

end Skiff
