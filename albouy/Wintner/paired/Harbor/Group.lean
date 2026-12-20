module

public import Harbor.Physical

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable [Fintype ι]

def cluster (u : Row ι ℝ) (i : ι) : Finset ι :=
  Finset.univ.filter fun j=>u j=u i

lemma inside {i j : ι} : j∈cluster u i ↔ u j=u i := by simp [cluster]

def mass (m : ι→ℝ) (u : Row ι ℝ) (i : ι) := ∑ j∈cluster u i,m j

def mean (m : ι→ℝ) (u : Row ι ℝ) (i : ι) (Q : Row ι ℝ) :=
  (mass m u i)⁻¹ • ∑ j∈cluster u i,m j • Q j

def group (m : ι→ℝ) (u : Row ι ℝ) (i j : ι) (q : ℝ→Row ι ℝ) (t : ℝ) :=
  mean m u j (q t)-mean m u i (q t)

lemma positive (m₀ : ∀ i, 0<m i) (i : ι) (u : Row ι ℝ) : 0<mass m u i :=
  Finset.sum_pos (fun j _=>m₀ j) ⟨i,inside.mpr rfl⟩

lemma mean_dot (m₀ : ∀ i,0<m i) (i : ι) (u : Row ι ℝ) {Q : Row ι ℝ}
    (h : ∀ j,N ⬝ᵥ Q j=b) : N ⬝ᵥ mean m u i Q=b := by
  simp only [mean,dotProduct_smul,dotProduct_sum,h,smul_eq_mul]
  rw [← Finset.sum_mul]
  exact inv_mul_cancel_left₀ (positive m₀ i u).ne' b

lemma smooth_mean (q₀ : ContDiffAt ℝ ∞ q t) (m : ι→ℝ) (u : Row ι ℝ) (i : ι) :
    ContDiffAt ℝ ∞ (fun s => mean m u i (q s)) t :=
  (ContDiffAt.sum (s:=cluster u i) (f:=fun j s=>m j • q s j)
    (fun j _=>(contDiffAt_pi.mp q₀ j).const_smul (m j))).const_smul ((mass m u i)⁻¹)

lemma derivative_mean {Q : Row ι ℝ} (q₀ : HasDerivAt q Q t) (m : ι→ℝ) (u : Row ι ℝ) (i : ι) :
    HasDerivAt (fun s=>mean m u i (q s)) (mean m u i Q) t :=
  (HasDerivAt.fun_sum (u:=cluster u i) (fun j _=>(hasDerivAt_pi.mp q₀ j).const_smul (m j))).const_smul ((mass m u i)⁻¹)

lemma derivative_group {Q : Row ι ℝ} (q₀ : HasDerivAt q Q t) (m : ι→ℝ) (u : Row ι ℝ) (i j : ι) :
    HasDerivAt (group m u i j q) (mean m u j Q-mean m u i Q) t :=
  (derivative_mean q₀ m u j).sub (derivative_mean q₀ m u i)

lemma Exterior.group_arc (r : Exterior m I q v u) (i j : ι) :
    Arc q (group m u i j q) (group m u i j v) (group m u i j (acc m q)) where
  smooth := by
    filter_upwards [r.late] with s e
    exact (smooth_mean (r.run.smooth e).1 m u j).sub (smooth_mean (r.run.smooth e).1 m u i)
  law := by
    filter_upwards [r.late] with s e
    exact ⟨derivative_group (r.run.first s e) m u i j,derivative_group (r.run.second s e) m u i j⟩
  tangent := by
    refine Eventually.of_forall fun s n p=>?_
    have k (j : ι) : n ⬝ᵥ q s j=n ⬝ᵥ q s i := sub_eq_zero.mp (by rw [←dotProduct_sub];exact p j i)
    have f (j : ι) := on_force j m p
    rw [group,group,acc,dotProduct_sub,dotProduct_sub,mean_dot r.run.mass j _ k,
        mean_dot r.run.mass i _ k,mean_dot r.run.mass j _ f,mean_dot r.run.mass i _ f]
    simp

end Harbor
