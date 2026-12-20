module

public import Skiff.Point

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
variable [Fintype ι] (p : Exterior m I q v u) (reg : Points n₀ q)
include p reg

lemma reaction (i : ι) :
    Grid n₀ (fun s=>s^6 • mean m u i (acc m q (s^3))) := by
  suffices h : Grid n₀ (fun s=>mean m u i (force m (point q s))) by
    refine h.congr ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s h
    rw [point,force_rescale q m (by positivity),mean_scale,←pow_mul]
  have e (j:ι) (hj : j∈cluster u i) :
      Grid n₀ (fun s=>remote m u i (point q s) j) := by
    apply Grid.total (D:=fun l t=>toward m (point q t) j l)
    intro l hl
    apply reg.leg_grid p (j:=l) (i:=j)
    rw [inside.mp hj]
    exact fun g=>Finset.mem_compl.mp hl (inside.mpr g)
  simp_rw [external m u i]
  exact (Grid.total (D:=fun j t=>m j • remote m u i (point q t) j)
    (cluster u i) (fun j hj=>(e j hj).smul (track_const _ (m j)))).smul
    (track_const _ (mass m u i)⁻¹)

lemma feedback (b : Pair u i j) (l : Step (Harbor.edge q i j) (Harbor.edge v i j) n₀) :
    Grid n₀ (pull (fun t=>Harbor.residual m u i j (q t))) := by
  let D (k:ι) (t:ℝ):= t • (toward m (point q t) j k - toward m (point q t) i k)
  have h (k:ι) (hk : k∈(cluster u i)ᶜ) : Grid n₀ (D k) := by
    have x : u k-u i≠0:=sub_ne_zero.mpr fun e=>Finset.mem_compl.mp hk (inside.mpr e)
    have e:=leg_limit p j k
    rw [b.same] at e
    refine (reg.gap j k).gradient (reg.gap i k) e (leg_limit p i k) x ?_ (m k)
    refine ((difference p i j b.apart l).smul (track_const _ (-1))).congr ?_
    exact Eventually.of_forall fun t=>by simp only [neg_one_smul,←smul_neg,gap];congr 1;abel
  refine (Grid.total _ h).congr ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t e
  dsimp only [D]
  rw [←Finset.smul_sum,Finset.sum_sub_distrib]
  change t • (remote m u i (point q t) j-remote m u i (point q t) i)=_
  rw [point,remote_scale _ _ _ _ _ (pow_pos e 3),remote_scale _ _ _ _ _ (pow_pos e 3),
    ←smul_sub,smul_smul,pull,Harbor.residual]
  congr 1
  ring

end Skiff
