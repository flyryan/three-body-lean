module

public import Skiff.Bearing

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
variable [Fintype ι]

lemma refund (hm : ∀ i, 0<m i) (i : ι) {K : V ps}
    (r : Tops (fun s=>mean m u i (q s)) K)
    (d : ∀ j, i≠j → u j=u i → ∀ n, Grid n
      (fun s=>s • (q s j-q s i))) :
    Tops (fun s=>q s i) K := by
  have g (j:ι) (e : j∈cluster u i) (n : ℕ) :
      Grid n (fun s=>s • (q s j-q s i)) := by
    by_cases b : i=j
    · subst j
      exact (fixed n 0).congr (Eventually.of_forall fun s=>by simp only [sub_self,smul_zero])
    exact d j b (inside.mp e) n
  let f := fun s:ℝ=>(mass m u i)⁻¹ • (∑ j∈cluster u i,m j • (s • (q s j-q s i)))
  have h (n:ℕ) : Grid n f :=
    (Grid.total (D:=fun j s=>m j • (s • (q s j-q s i))) (cluster u i)
      (fun j e=>(g j e n).smul (track_const _ _))).smul (track_const _ _)
  intro k
  have b:=(r k).sub (Read.shift (f:=fun s=>f s k) (fun n=>h n k))
  rw [sub_zero] at b
  refine b.congr ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s l
  have a : f s=s • ((mass m u i)⁻¹ • (∑ j∈cluster u i,m j • (q s j-q s i))) := by
    dsimp only [f]
    rw [smul_comm s]
    congr 1
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _=>smul_comm (m j) s (q s j-q s i)
  rw [a,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ l.ne']
  exact congrFun (rejoin (u:=u) hm i (q s)) k

end Skiff
