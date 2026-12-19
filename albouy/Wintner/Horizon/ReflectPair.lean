module

public import Horizon.LeanPlane

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Four Tilt Finset
open scoped Matrix
variable {m : Label → ℝ} {u : Row Label ℝ} {x y z : V ℝ} {A : Kernel ℝ}
  {k : ℝ} {i j l o : Label} {g : Profile}

variable {σ : Equiv.Perm Label} {e : Bool} {c r : ℝ} {n : V ℝ} {b : Row Label ℝ}
variable {I : Set ℝ} {q v : ℝ → Row Label ℝ}

def shift (σ : Equiv.Perm Label) (x : V ℝ) (e : Bool) (b : Row Label ℝ) :=
  b 0-move x e (b (σ 0))

def alter (σ : Equiv.Perm Label) (x : V ℝ) (e : Bool) (b : Row Label ℝ) :=
  Four.image σ x e (shift σ x e b) b

lemma move_dot (x : V ℝ) (e : Bool) (a b : V ℝ) :
    move x e a ⬝ᵥ move x e b=a ⬝ᵥ b := by
  have k (a : V ℝ) : move x e a ⬝ᵥ move x e a=a ⬝ᵥ a := by
    rw [←len_sq,move_length,len_sq]
  have h := k (a+b)
  simp only [move_add,add_dotProduct,dotProduct_add,k,dotProduct_comm (move x e b) (move x e a),
    dotProduct_comm b a] at h
  linarith

lemma Flat.image (f : Flat u) (σ : Equiv.Perm Label) (x : V ℝ) (e : Bool) (a : V ℝ) :
    Flat (Four.image σ x e a u) := by
  obtain ⟨n,k,g⟩ := f
  refine ⟨move x e n,fun h => k (move_inj x e (h.trans (move_zero x e).symm)),?_⟩
  intro i j
  rw [Four.image,Four.image,add_sub_add_left_eq_sub,←move_sub,move_dot]
  exact g _ _

lemma Separate.duo (s : Separate m I q v u) (h : Gives m q u b)
    (f : ∀ᶠ t in atTop,Flat (q t)) (hm : ∀ i, m (σ i)=m i) (hu : Linked σ x e u) :
    ∃ q' v', Duo m I q v q' v' u b (alter σ x e b) := by
  let z := shift σ x e b
  let y := shift σ x e u
  let q' (t : ℝ) := Four.image σ x e (z+(t-0) • y) (q t)
  have u₁ : u=Four.image σ x e y u := linked_image hu 0
  have g : Gives m q' u (alter σ x e b) := by
    intro j
    have w := ((linearMove x e).toContinuousLinearMap.continuous.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp h.tend (σ j))).const_add z
    have d : Tendsto (fun t => corrected m q' u t j) atTop (𝓝 (alter σ x e b j)) :=
      w.congr fun t => (residual hm u₁ z q j t).symm
    intro k
    simpa only [corrected,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      mul_comm (Real.log _)] using tendsto_pi_nhds.mp d k
  have d : Tendsto (fun t => q t-q' t) atTop (𝓝 (b-alter σ x e b)) := by
    refine (h.tend.sub g.tend).congr' ?_
    filter_upwards with t
    simp [corrected]
  have l : Tendsto (atScale q') atTop (𝓝 u) := by
    refine (show Tendsto (fun t => atScale q t - t⁻¹ • (q t-q' t)) atTop (𝓝 u)
      from by simpa only [zero_smul,sub_zero] using s.limit.sub (tendsto_inv_atTop_zero.smul d)).congr' ?_
    exact Eventually.of_forall fun t => by simp [atScale,smul_sub]
  exact ⟨q',_,s,⟨s.run.image hm x e z y 0,s.late,s.away,l⟩,h,g,f,
    f.mono fun _ a => a.image σ x e _⟩

end Horizon
