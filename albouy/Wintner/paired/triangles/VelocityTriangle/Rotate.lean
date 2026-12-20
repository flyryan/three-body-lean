module

public import VelocityTriangle.Axes

@[expose] public section
noncomputable section
namespace VelocityTriangle
open Set Filter Topology Outbound ParabolicEscape
open scoped NNReal ContDiff Matrix
open Metric
variable {K a b c s t : ℝ} {x y D U A B C Y W L : Chart} {F : Chart → Chart}
  {h:ℝ→Chart} {G:ℝ→Chart→Chart}
open Tilt
variable {d f n u v w g : V ℝ} {ι:Type} {q p : ℝ→Four.Row ι ℝ} {M:ι→ℝ} {I:Set ℝ}

def push (d f n g:V ℝ) (x:Four.Row ι ℝ) : Four.Row ι ℝ :=
  fun i=>axes d f n (x i) + g

lemma push_diff (d f n g:V ℝ) (x:Four.Row ι ℝ) (i j:ι) :
    push d f n g x i - push d f n g x j = axes d f n (x i-x j) := by
  rw [map_sub];exact add_sub_add_right_eq_sub _ _ _

lemma push_apart {x:Four.Row ι ℝ} (g:V ℝ) (o:Ortho d f n) (a:Four.Apart x) :
    Four.Apart (push d f n g x) :=
  fun i j h eq=>a i j h (axes_inj o (add_right_cancel eq))

lemma push_force [Fintype ι] (M:ι→ℝ) (x:Four.Row ι ℝ) (o:Ortho d f n)
    (g:V ℝ) (i:ι) : Four.force M (push d f n g x) i =
        axes d f n (Four.force M x i) := by
  simp only [Four.force,push_diff,axes_len o,map_sum,map_smul]

lemma push_law [Fintype ι] (o:Ortho d f n) (g:V ℝ) (b:Four.Physical M I q p) :
    Four.Physical M I (fun t=>push d f n (t • g) (q t)) (fun t=>push d f n g (p t)) := by
  refine ⟨b.mass,b.open_time,b.interval,fun t i=>push_apart _ o (b.apart t i),?_,?_⟩
  · intro t i
    apply hasDerivAt_pi.mpr
    intro j
    have u:=(hasDerivAt_id' t).smul_const g
    rw [one_smul] at u
    exact ((axes d f n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi.mp (b.first t i) j)).add u
  · intro t i
    apply hasDerivAt_pi.mpr
    intro j
    rw [push_force M _ o]
    exact ((axes d f n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi.mp (b.second t i) j)).add_const g

lemma push_flat (o:Ortho d f n) (g:V ℝ) (x:Four.Row ι ℝ)
    (p:∃ h:V ℝ,h≠0 ∧ ∀ i j,(x i-x j) ⬝ᵥ h=0) :
    ∃ h:V ℝ,h≠0 ∧ ∀ i j,(push d f n g x i-push d f n g x j) ⬝ᵥ h=0 := by
  obtain ⟨h,m,b⟩:=p
  refine ⟨axes d f n h,fun z=>m (axes_inj o (z.trans (map_zero _).symm)),fun i j=>?_⟩
  rw [push_diff,axes_dot o,b]

lemma push_turn (o:Ortho d f n) (g:V ℝ) (b:¬Four.Plane I q) :
    ¬Four.Plane I (fun t=>push d f n (t • g) (q t)) := by
  rintro ⟨z,p,a⟩
  obtain ⟨u,rfl⟩:=axes_onto o z
  apply b
  refine ⟨u,fun e=>p (by rw [e,map_zero]),fun t i j k=>?_⟩
  have c:=a t i j k
  rw [push_diff,axes_dot o] at c
  exact c

end VelocityTriangle
