module

public import Harbor.Remote

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable [Fintype ι]

lemma force_cont (m : ι→ℝ) (u : Row ι ℝ) (i : ι) :
    ContinuousAt (fun s=>mean m u i (force m s)) u := by
  simp_rw [external m u i,mean,remote]
  have e (j : ι) (hj : j∈cluster u i) :
      ContinuousAt (fun s=>∑ k∈(cluster u i)ᶜ,toward m s j k) u := by
    refine tendsto_finsetSum (f:=fun k s=>toward m s j k) (a:=fun k=>toward m u j k)
      _ fun k hk=>(spread_force m ?_).tendsto
    rw [inside.mp hj]
    exact fun eq=>Finset.mem_compl.mp hk (inside.mpr eq)
  have h : ContinuousAt (fun s=>∑ j∈cluster u i,m j • ∑ k∈(cluster u i)ᶜ,toward m s j k) u :=
    tendsto_finsetSum (f:=fun j s=>m j • remote m u i s j) (a:=fun j=>m j • remote m u i u j)
      _ fun j hj=>tendsto_const_nhds.smul (e j hj).tendsto
  exact (tendsto_const_nhds (x:=(mass m u i)⁻¹)).smul h.tendsto

lemma mean_cont (m : ι→ℝ) (u : Row ι ℝ) (i : ι) :
    Continuous (mean m u i) := by unfold mean; fun_prop

lemma mean_scale (m : ι→ℝ) (u : Row ι ℝ) (i : ι) (Q : Row ι ℝ) (b : ℝ) :
    mean m u i (b • Q) = b • mean m u i Q := by
  unfold mean
  rw [smul_comm b]
  congr 1
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _=>smul_comm (m j) b _

lemma mean_limit (m₀ : ∀ i, 0<m i) (i : ι) (u : Row ι ℝ) :
    mean m u i u = u i := by
  have e : ∑ j∈cluster u i,m j • u j=mass m u i • u i := by
    rw [mass,Finset.sum_smul]
    exact Finset.sum_congr rfl fun j h=>by rw [inside.mp h]
  rw [mean,e,inv_smul_smul₀ (positive m₀ i u).ne']

open Horizon
lemma force_rescale (q : ℝ → Row ι ℝ) (m : ι → ℝ) (s : 0<t) :
    force m (t⁻¹ • q t) = t^2 • acc m q t := by
  ext i k
  simp only [acc,Pi.smul_apply,smul_eq_mul,←force_scale q m i k s]
  change force m (atScale q t) i k = _
  field_simp

end Harbor
