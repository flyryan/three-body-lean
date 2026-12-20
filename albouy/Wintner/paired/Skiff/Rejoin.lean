module

public import Skiff.Centre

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
def Small (u : Row ι ℝ) : Prop :=
  ∀ i j,i≠j → u j=u i → ∀ k,u k=u i → k=i ∨ k=j

structure Slice (u : Row ι ℝ) (q v : ℝ→Row ι ℝ) (n : ℕ) : Prop where
  points : Points n q
  pairs : ∀ i j,Pair u i j → Step (Harbor.edge q i j) (Harbor.edge v i j) n

variable [Fintype ι]

lemma rejoin (a : ∀ i,0<m i) (i : ι) (Q : Row ι ℝ) :
    mean m u i Q - (mass m u i)⁻¹ • (∑ j∈cluster u i,m j • (Q j-Q i))=Q i := by
  simp only [mean,smul_sub,Finset.sum_sub_distrib]
  rw [sub_sub_cancel,←Finset.sum_smul]
  exact inv_smul_smul₀ (positive a i u).ne' _

lemma Slice.in_group (r : Slice u q v n₀) (p : Exterior m I q v u) (l₀ : Small u)
    (e : u j=u i) : Grid (n₀+1) (gap q i j) := by
  by_cases b : i=j
  · subst j
    exact (fixed (n₀+1) 0).congr (Eventually.of_forall fun _=>(sub_self _).symm)
  have k:=difference p i j b (r.pairs i j ⟨b,e,l₀ i j b e⟩)
  intro t
  refine (k t).shift.congr ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s h
  rw [Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ h.ne']

lemma Slice.next_points (r : Slice u q v n₀) (p : Exterior m I q v u) (l₀ : Small u) :
    Points (n₀+1) q := by
  intro i
  have w:=Grid.total (D:=fun j t=>m j • gap q i j t) (n₀:=n₀+1) (cluster u i)
    (fun j b=>(r.in_group p l₀ (inside.mp b)).smul (track_const _ _))
  refine ((home_track p r.points i).sub (w.smul (track_const _ (mass m u i)⁻¹))).congr ?_
  refine Eventually.of_forall fun s=>?_
  have d := rejoin (u:=u) p.run.mass i (point q s)
  rw [show mean m u i (point q s) = home m u q i s from mean_scale _ _ _ _ _] at d
  exact d

end Skiff
