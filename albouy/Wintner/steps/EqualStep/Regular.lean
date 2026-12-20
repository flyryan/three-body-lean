module

public import EqualStep.Series

@[expose] public section
noncomputable section
namespace EqualStep
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {f g h q v : ℝ → ℝ} {u w a c d b : ℝ} {n i k : ℕ} {s p r : ps}

lemma regular_const (n : ℕ) (a : ℝ) : Regular n (fun _ => a) := ⟨_,const a n⟩

lemma Regular.ready (h : Regular n f) : Ready n f := h.elim fun _ e => ⟨_,e⟩

lemma Regular.rate (r : Regular (n+1) f) (h : Tendsto f atTop (𝓝 a)) :
    Quick 1 (fun t => f t - a) := r.ready.rate h

lemma Regular.add (h : Regular n f) (a : Regular n g) :
    Regular n (fun t => f t + g t) := h.elim fun _ h => a.elim fun _ a => ⟨_,h.add a⟩

lemma Regular.sub (h : Regular n f) (a : Regular n g) :
    Regular n (fun t => f t - g t) := h.elim fun _ h => a.elim fun _ a => ⟨_,h.sub a⟩

lemma Regular.mul (h : Regular n f) (a : Regular n g) :
    Regular n (fun t => f t * g t) := h.elim fun _ h => a.elim fun _ a => ⟨_,h.mul a⟩

lemma Regular.pow (h : Regular n f) (m : ℕ) :
    Regular n (fun t => f t ^ m) := by
  induction m with
  | zero => simpa using regular_const n 1
  | succ m u => simpa only [pow_succ] using u.mul h

lemma Regular.congr (h : Regular n f) (e : f =ᶠ[atTop] g) : Regular n g :=
  h.elim fun _ a => ⟨_,a.congr e⟩

lemma Regular.sum {ι : Type} (s : Finset ι) {F : ι → ℝ → ℝ}
    (e : ∀ i∈s, Regular n (F i)) : Regular n (fun t => ∑ i∈s, F i t) := by
  induction s using Finset.induction with
  | empty => simpa using regular_const n 0
  | @insert i s b h =>
    simp only [Finset.sum_insert b]
    exact (e i (by simp)).add (h fun j hj => e j (Finset.mem_insert_of_mem hj))

/-- The same half-order iteration as Horizon.bootstrap, with no logarithms. -/
lemma regular_boot (b : Tendsto f atTop (𝓝 a)) (h : Quick 1 (fun t => a-f t))
    (step : ∀ g : ℝ → ℝ, Regular (n+1) g → Tendsto g atTop (𝓝 a) →
      ∃ r u, Regular (n+1) r ∧ Quick 1 u ∧ ∀ᶠ t in atTop, r t-f t=(g t-f t)*u t) :
    Regular (n+1) f := by
  have go (k : ℕ) : ∃ g : ℝ → ℝ, Regular (n+1) g ∧ Quick (k+1) (fun t => g t-f t) := by
    induction k with
    | zero => exact ⟨_,regular_const _ a,h⟩
    | succ k gh =>
      obtain ⟨g,r,j⟩ := gh
      have l : Tendsto g atTop (𝓝 a) := by simpa using j.lim.add b
      obtain ⟨z,u,x,y,e⟩ := step g r l
      exact ⟨z,x,(j.succ y).congr (e.mono fun _ h => h.symm)⟩
  obtain ⟨g,⟨p,r⟩,z⟩ := go (2*n+1)
  rw [show 2*n+1+1=2*(n+1) by omega] at z
  refine ⟨p,r.change ?_⟩
  exact (z.tiny.mul (tendsto_const_nhds (x:=(-1:ℝ)))).congr <|
    Eventually.of_forall fun t => by dsimp only; ring

lemma Regular.inverse (r : Regular n f) (l : Tendsto f atTop (𝓝 a)) (z : a≠0) :
    Regular n (fun t => (f t)⁻¹) := by
  cases n with
  | zero => exact regular_zero (l.inv₀ z)
  | succ n =>
    have q : Quick 1 (fun t => a⁻¹-(f t)⁻¹) := by
      refine ((r.rate l).mul ((l.const_mul a).inv₀ (mul_ne_zero z z))).congr ?_
      filter_upwards [l.eventually_ne z] with t ht
      field_simp
    refine regular_boot (l.inv₀ z) q ?_
    intro g v d
    have m := (v.mul r).rate (d.mul l)
    refine ⟨_,_,v.mul ((regular_const _ 2).sub (v.mul r)),
      (m.mul (tendsto_const_nhds (x:=(-1:ℝ)))),?_⟩
    filter_upwards [l.eventually_ne z] with t H
    rw [inv_mul_cancel₀ z]
    field_simp
    ring

lemma Regular.root (r : Regular n f) (l : Tendsto f atTop (𝓝 a)) (z : 0<a) :
    Regular n (fun t => √(f t)) := by
  cases n with
  | zero => exact regular_zero l.sqrt
  | succ n =>
    have za := Real.sqrt_pos.mpr z
    have q : Quick 1 (fun t => √a-√(f t)) := by
      refine ((r.rate l).mul ((l.sqrt.add_const (√a)).inv₀ (by positivity) |>.neg)).congr ?_
      filter_upwards [l.eventually (lt_mem_nhds z)] with t ht
      change 0 < f t at ht
      field_simp
      nlinarith [Real.sq_sqrt z.le,Real.sq_sqrt ht.le]
    refine regular_boot l.sqrt q ?_
    intro g d lg
    have e := d.rate lg
    have u : Quick 1 (fun t => ((√a-√(f t))-(g t-√a))*(2*√a)⁻¹) := by
      refine Quick.mul ?_ tendsto_const_nhds
      simpa only [Quick,mul_sub,sub_zero] using
        (show Tendsto _ _ _ from q).sub (show Tendsto _ _ _ from e)
    refine ⟨_,_,d.add ((r.sub (d.pow 2)).mul (regular_const _ (2*√a)⁻¹)),u,?_⟩
    filter_upwards [l.eventually (lt_mem_nhds z)] with t ht
    change 0 < f t at ht
    field_simp
    nlinarith [Real.sq_sqrt ht.le]

end EqualStep
