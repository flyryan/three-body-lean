module

public import ThreeBody.SpaceSturmFar

/-! # Sturm–Tarski on the full real line, including repeated roots. -/
@[expose] public section
noncomputable section
open Set Filter Polynomial SignType
open scoped Topology
namespace ThreeBody.Space.RootSigns

def score (σ : ℝ[X] → SignType) (l : List ℝ[X]) : ℤ :=
  (l.map (fun p => (σ p : ℤ))).sum

def difference (p q : ℝ[X]) : ℤ := score high (chain p q) - score low (chain p q)

lemma score_cons (σ : ℝ[X] → SignType) (p : ℝ[X]) (l : List ℝ[X]) :
    score σ (p::l) = (σ p : ℤ)+score σ l := by
  rw [score,List.map_cons,List.sum_cons]; rfl

lemma score_change (x : ℝ) (l : List ℝ[X]) :
    score (signRight x) l-score (before x) l=(l.map (jump x)).sum := by
  induction l with
  | nil => simp [score]
  | cons p l ih =>
    rw [score_cons,score_cons,List.map_cons,List.sum_cons,jump,←ih]
    ring

lemma score_trace {f : Filter ℝ} {σ : ℝ[X] → SignType} (l : List ℝ[X])
    (h : ∀ p, ∀ᶠ y in f, signRight y p=σ p) :
    ∀ᶠ y in f, score (signRight y) l=score σ l := by
  induction l with
  | nil => exact Eventually.of_forall fun _ => rfl
  | cons p l ih =>
    filter_upwards [ih,h p] with y hy hp
    rw [score_cons,score_cons,hp,hy]

lemma difference_step {p q : ℝ[X]} (hp : p≠0) (hq : q≠0) :
    difference p q = (high p : ℤ)*high q-(low p : ℤ)*low q + difference q (-p%q) := by
  unfold difference
  rw [chain_step hp hq,score_cons,score_cons,high_mul,low_mul,coe_mul,coe_mul]
  ring

lemma difference_zero (p : ℝ[X]) : difference p 0=0 := by
  by_cases h : p=0 <;> simp [difference,chain,sturmSeq_zero_right,h,adjacent,score]

/-- The Sturm–Tarski sign query on the full real line. Each distinct
real root contributes once, even for nonsquarefree input. -/
theorem sturm_tarski {p : ℝ[X]} (hp : p≠0) (w : ℝ[X]) :
    difference p (derivative p*w) =
      2 * ∑ x ∈ p.roots.toFinset, (sign (eval x w) : ℤ) := by
  let l := chain p (derivative p*w)
  let f := fun x => score (signRight x) l
  rw [Finset.mul_sum]
  refine total_jump _ (fun x => 2*(sign (eval x w) : ℤ)) f _ _
    (fun x => score_trace l (fun q => to_right q x)) ?_ (score_trace l top) (score_trace l bottom)
  intro x
  filter_upwards [score_trace l (fun q => to_left q x)] with y hy
  unfold f
  rw [hy,score_change]
  have hm : x∈p.roots.toFinset ↔ eval x p=0 := by
    rw [Multiset.mem_toFinset,mem_roots hp]
    rfl
  simp only [hm]
  exact index_probe hp w x

end ThreeBody.Space.RootSigns
