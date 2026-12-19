module

public import Horizon.Head

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

variable {n k : ℕ} {a : ℝ} {f g : ℝ → ℝ}

lemma ready_const (n) (a : ℝ) : Ready n (fun _ => a) := (head_const a).full n

lemma ready_zero (h : Tendsto f atTop (𝓝 a)) : Ready 0 f := by
  obtain ⟨p,r⟩ := ready_const 0 a
  exact ⟨p,r.change (by simpa [Tiny] using h.sub_const a)⟩

lemma Ready.congr (b : Ready n f) (e : f =ᶠ[atTop] g) : Ready n g := by
  obtain ⟨p,a⟩ := b
  refine ⟨p,⟨a.degree,a.rem.congr ?_⟩⟩
  filter_upwards [e] with t et
  simp only [et]

lemma Ready.add (a : Ready n f) (b : Ready n g) : Ready n (fun t => f t + g t) := by
  obtain ⟨_,h⟩ := a
  obtain ⟨_,l⟩ := b
  exact ⟨_,h.plus l⟩

lemma Ready.sub (a : Ready n f) (b : Ready n g) : Ready n (fun t => f t - g t) := by
  obtain ⟨_,h⟩ := a
  obtain ⟨_,l⟩ := b
  exact ⟨_,h.minus l⟩

lemma Ready.mul (a : Ready n f) (b : Ready n g) : Ready n (fun t => f t * g t) := by
  obtain ⟨_,h⟩ := a
  obtain ⟨_,l⟩ := b
  exact ⟨_,h.mul l⟩

lemma Ready.pow (a : Ready n f) (m : ℕ) : Ready n (fun t => f t ^ m) := by
  induction m with
  | zero => simpa using ready_const n 1
  | succ m h => simpa only [pow_succ] using h.mul a

lemma ready_sum {ι : Type} (s : Finset ι) {u : ι → ℝ → ℝ}
    (h : ∀ i∈s, Ready n (u i)) : Ready n (fun t => ∑ i∈s, u i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ready_const n 0
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self _ _)).add (ih (fun j u => h j (Finset.mem_insert_of_mem u)))

def Quick (k : ℕ) (f : ℝ → ℝ) : Prop := Tendsto (fun t => (√t)^k * f t) atTop (𝓝 0)

lemma Quick.congr (b : Quick k f) (e : f =ᶠ[atTop] g) : Quick k g :=
  Tendsto.congr' (e.mono fun _ d => by dsimp;rw [d]) b

lemma Quick.mul (b : Quick k f) (h : Tendsto g atTop (𝓝 a)) :
    Quick k (fun t => f t * g t) := by
  simpa only [Quick,mul_assoc,zero_mul] using (show Tendsto _ _ _ from b).mul h

lemma Quick.succ (x : Quick k f) (y : Quick 1 g) : Quick (k+1) (fun t => f t*g t) := by
  have h := (show Tendsto _ _ _ from x).mul (show Tendsto _ _ _ from y)
  simp only [zero_mul] at h
  exact h.congr' (Eventually.of_forall fun t => by ring)

lemma Quick.tiny (b : Quick (2*n) f) : Tiny n f := by
  refine Tendsto.congr' ?_ b
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [pow_mul,Real.sq_sqrt ht]

lemma Ready.rate (r : Ready (n+1) f) (h : Tendsto f atTop (𝓝 a)) :
    Quick 1 (fun t => f t - a) := by
  obtain ⟨p,u⟩ := r.down (show 1≤n+1 by omega)
  have e := (beats (p 1) (r:=1/2) (by norm_num))
  have m := (show Tendsto _ _ _ from u.rem).div_atTop Real.tendsto_sqrt_atTop
  have j (t : ℝ) : cut p 1 t = a + (p 1).eval (Real.log t) / t := by
    have w := eq_C_of_natDegree_le_zero (u.degree 0 (by decide))
    rw [tendsto_nhds_unique u.value h] at w
    rw [cut_next,pow_one]
    simp [cut,w]
  have y := m.add e
  rw [zero_add] at y
  refine y.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [j,pow_one,pow_one,←Real.sqrt_eq_rpow]
  field_simp
  rw [Real.sq_sqrt ht.le]
  ring

end Horizon
