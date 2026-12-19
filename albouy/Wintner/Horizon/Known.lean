module

public import Horizon.Step

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

/-- A finite logarithmic expansion together with the first rough rate.
The rate is used only to get the first nontrivial term by integration. -/
structure Known (n : ℕ) (f : ℝ → ℝ) (a : ℝ) : Prop where
  ready : Ready n f
  quick : Quick 1 (fun t => f t-a)

variable {n r : ℕ} {f g : ℝ → ℝ} {a b : ℝ}

lemma Quick.add (k : Quick r f) (l : Quick r g) : Quick r (fun t => f t+g t) := by
  simpa only [Quick,mul_add,add_zero] using (show Tendsto _ _ _ from k).add (show Tendsto _ _ _ from l)

lemma Quick.sub (k : Quick r f) (l : Quick r g) : Quick r (fun t => f t-g t) := by
  simpa only [Quick,mul_sub,sub_zero] using (show Tendsto _ _ _ from k).sub (show Tendsto _ _ _ from l)

lemma known_const (n) (a : ℝ) : Known n (fun _ => a) a :=
  ⟨ready_const _ a, by simp [Quick]⟩

namespace Known

lemma lim (k : Known n f a) : Tendsto f atTop (𝓝 a) := by simpa using k.quick.lim.add_const a

lemma congr (k : Known n f a) (e : f =ᶠ[atTop] g) : Known n g a :=
  ⟨k.ready.congr e,k.quick.congr (e.mono fun _ h => by dsimp;rw [h])⟩

lemma add (k : Known n f a) (l : Known n g b) : Known n (fun t => f t+g t) (a+b) :=
  ⟨k.ready.add l.ready,(k.quick.add l.quick).congr (Eventually.of_forall fun _ => by dsimp;abel)⟩

lemma sub (k : Known n f a) (l : Known n g b) : Known n (fun t => f t-g t) (a-b) :=
  ⟨k.ready.sub l.ready,(k.quick.sub l.quick).congr (Eventually.of_forall fun _ => by dsimp;abel)⟩

lemma mul (k : Known n f a) (l : Known n g b) : Known n (fun t => f t*g t) (a*b) := by
  refine ⟨k.ready.mul l.ready,((k.quick.mul l.lim).add
    (l.quick.mul (tendsto_const_nhds (x:=a)))).congr (Eventually.of_forall fun t => ?_)⟩
  dsimp
  ring

lemma pow (k : Known n f a) (d : ℕ) : Known n (fun t => f t^d) (a^d) := by
  induction d with
  | zero => simpa using known_const n 1
  | succ i ih => simpa only [pow_succ] using ih.mul k

lemma inv (k : Known n f a) (h : a≠0) : Known n (fun t => (f t)⁻¹) a⁻¹ := by
  have u := k.lim.inv₀ h
  refine ⟨k.ready.inverse k.lim h,(k.quick.mul (u.mul_const (-(a⁻¹)))).congr ?_⟩
  filter_upwards [k.lim.eventually_ne h] with t ht
  field_simp
  ring

lemma root (k : Known n f a) (h : 0<a) : Known n (fun t => √(f t)) √a := by
  have u := Real.sqrt_pos.mpr h
  have w := k.lim.sqrt.add_const (√a)
  refine ⟨k.ready.root k.lim h,(k.quick.mul (w.inv₀ (by positivity))).congr ?_⟩
  filter_upwards [k.lim.eventually (lt_mem_nhds h)] with t ht
  have y : 0<f t := ht
  have z : √(f t)+√a ≠ 0 := by positivity
  rw [←div_eq_mul_inv,div_eq_iff z,mul_comm,←sq_sub_sq,Real.sq_sqrt h.le,Real.sq_sqrt y.le]

end Known

lemma known_sum {ι : Type} (s : Finset ι) {u : ι → ℝ → ℝ} {v : ι → ℝ}
    (h : ∀ i∈s, Known n (u i) (v i)) : Known n (fun t => ∑ i∈s, u i t) (∑ i∈s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using known_const n 0
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (h i (by simp)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Horizon
