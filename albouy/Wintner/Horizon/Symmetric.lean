module

public import Horizon.Unique
public import Four.Plane

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {I : Set ℝ}
  {q v : ℝ → Row ι ℝ} {u : Row ι ℝ}

variable {b : Row ι ℝ} {σ : Equiv.Perm ι} {L : V ℝ} {e : Bool}

def corrected (m : ι → ℝ) (q : ℝ → Row ι ℝ) (u : Row ι ℝ) (t : ℝ) :=
  q t - t • u + Real.log t • force m u

lemma Gives.tend (h : Gives m q u b) :
    Tendsto (corrected m q u) atTop (𝓝 b) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => by
    simpa only [corrected,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      mul_comm (Real.log _)] using h i j

lemma residual {y : V ℝ} (hm : ∀ i, m (σ i)=m i)
    (l : u = Four.image σ L e y u) (x : V ℝ) (q : ℝ → Row ι ℝ) (i : ι) (t : ℝ) :
    corrected m (fun t => Four.image σ L e (x+(t-0) • y) (q t)) u t i =
      x + linearMove L e (corrected m q u t (σ i)) := by
  have c : force m u i=move L e (force m u (σ i)) :=
    (congrArg (fun z => force m z i) l).trans (image_force hm L y e u i)
  have f := congrFun l i
  simp only [corrected,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,map_add,map_sub,map_smul]
  rw [c,f,Four.image,Four.image,sub_zero,smul_add]
  change x + t • y + linearMove L e (q t (σ i)) - (t • y + t • linearMove L e (u (σ i))) +
    Real.log t • linearMove L e (force m u (σ i)) = _
  abel

lemma Separate.from_limits (s : Separate m I q v u) (h : Gives m q u b)
    {r w : ℝ → Row ι ℝ} (t : Physical m I r w) (k : Gives m r u b) :
    ∀ y ∈ I, q y=r y ∧ v y=w y := by
  have d := (tendsto_inv_atTop_zero.smul (difference_limit h k))
  have l : Tendsto (atScale r) atTop (𝓝 u) := by
    refine (show Tendsto (fun t => atScale q t - t⁻¹ • (q t-r t)) atTop (𝓝 u)
      from by simpa only [smul_zero,sub_zero] using s.limit.sub d).congr' ?_
    exact Eventually.of_forall fun y => by simp [atScale,smul_sub]
  exact s.unique ⟨t,s.late,s.away,l⟩ h k

theorem Separate.symmetric (s : Separate m I q v u) (h : Gives m q u b)
    (i : ι) (hm : ∀ i, m (σ i)=m i) (hu : Linked σ L e u) (hb : Linked σ L e b) :
    ∀ t ∈ I, Linked σ L e (q t) ∧ Linked σ L e (v t) := by
  let x := b i-move L e (b (σ i))
  let y := u i-move L e (u (σ i))
  have m₁ : u=Four.image σ L e y u := linked_image hu i
  have m₂ : b=Four.image σ L e x b := linked_image hb i
  have r := s.run.image hm L e x y 0
  have z : Gives m (fun t => Four.image σ L e (x + (t-0) • y) (q t)) u b := by
    intro j
    have w := ((linearMove L e).toContinuousLinearMap.continuous.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp h.tend (σ j))).const_add x
    have d : Tendsto (fun t => corrected m
        (fun t => Four.image σ L e (x+(t-0) • y) (q t)) u t j) atTop (𝓝 (b j)) := by
      rw [congrFun m₂ j]
      exact w.congr fun t => (residual hm m₁ x q j t).symm
    intro k
    simpa only [corrected,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      mul_comm (Real.log _)] using tendsto_pi_nhds.mp d k
  intro t ht
  obtain ⟨a,c⟩ := s.from_limits h r z t ht
  exact ⟨of_image a,of_image c⟩

theorem Separate.plane (s : Separate m I q v u) (h : Gives m q u b)
    (i : ι) (n : V ℝ) (hn : n≠0) (hu : ∀ i j, (u i-u j) ⬝ᵥ n=0)
    (hb : ∀ i j, (b i-b j) ⬝ᵥ n=0) : Plane I q := by
  have y := s.symmetric h i (fun _ => rfl) ((in_plane hn _).mpr hu) ((in_plane hn _).mpr hb)
  exact ⟨n,hn,fun t r => (in_plane hn _).mp (y t r).1⟩

end Horizon
