/-!
## The exterior angular momentum

In the Jacobi frame, r is the length of the selected pair and ρ the
distance to its centre. The limiting direction at a contact is local.
The angular momentum itself is independent of that direction.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Binary.Path

variable {P : Path} {t : ℝ} (i j : Fin 3)

def Around (P : Path) (t : ℝ) := ∃ d, ({P with D := d} : Path).Through t

lemma Around.w (h : P.Around t) : HasDerivAt P.w (P.Q t) t := by
  obtain ⟨_,h⟩ := h
  exact Clock.removable h.w h.Q (h.near.mono fun _ o => o.outer)

lemma Around.y (h : P.Around t) : HasDerivAt P.Y (P.w t) t := by
  obtain ⟨_,h⟩ := h
  exact h.y.hasDerivAt

lemma ν_pos (P : Path) : 0 < P.ν :=
  div_pos (mul_pos P.M.h₁ P.pair_pos) P.M.total_pos

def turn (x v : E) := x i*v j-x j*v i

lemma turn_rate {f g : Vector} {u v : E} (hf : HasDerivAt f u t) (hg : HasDerivAt g v t) :
    HasDerivAt (fun s => turn i j (f s) (g s)) (turn i j u (g t)+turn i j (f t) v) t := by
  convert! (((project hf i).mul (project hg j)).sub ((project hf j).mul (project hg i))) using 1
  unfold turn
  ring

def spin (P : Path) (t : ℝ) :=
  P.μ * turn i j (P.X t) (P.v t) + P.ν * turn i j (P.Y t) (P.w t)

lemma Ordinary.spin (o : P.Ordinary t) : HasDerivAt (P.spin i j) 0 t := by
  have d := ((turn_rate i j o.x o.inner).const_mul P.μ).add
    ((turn_rate i j o.y o.outer).const_mul P.ν)
  convert! d using 1
  simp only [F,Q,R,S,turn,PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul]
  have h₁ := P.M.total_pos
  have h₂ := P.pair_pos
  unfold μ ν b c
  field_simp
  ring

lemma Through.spin (h : P.Through t) : ContinuousAt (P.spin i j) t := by
  have e : (fun s => turn i j (P.X s) (P.v s)) =
      fun s => turn i j (P.axis s) (P.p s) := by
    funext s
    by_cases z : P.X s = 0
    · simp [turn,Path.p,Path.r,z]
    have hp := norm_ne_zero_iff.mpr z
    simp only [Path.axis,ite_eq_right z,unitEdge,turn,Path.p,Path.r,PiLp.smul_apply,smul_eq_mul]
    field_simp
  have w {f g : Vector} (u : ContinuousAt f t) (v : ContinuousAt g t) :
      ContinuousAt (fun s => turn i j (f s) (g s)) t :=
    ((at_coord u i).mul (at_coord v j)).sub ((at_coord u j).mul (at_coord v i))
  exact (continuousAt_const.mul (e.symm ▸ w h.axis h.p)).add
    (continuousAt_const.mul (w h.y.continuousAt h.w))

lemma Around.spin (h : P.Around t) : HasDerivAt (P.spin i j) 0 t := by
  obtain ⟨_,h⟩ := h
  exact Clock.removable (h.spin i j) continuousAt_const (h.near.mono fun _ o => o.spin i j)

lemma conserved (h : ∀ᶠ u in atTop, P.Around u) :
    ∃ L, ∀ᶠ u in atTop, P.spin i j u = L := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  have k : ∀ u ∈ Ioi T, HasDerivAt (P.spin i j) 0 u :=
    fun s hs => (hT s (le_of_lt hs)).spin i j
  have p : T+1 ∈ Ioi T := by simp
  exact ⟨_,(eventually_gt_atTop T).mono fun s hs =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun a ha => (k a ha).differentiableAt.differentiableWithinAt)
      (fun a ha => (k a ha).deriv) hs p⟩

lemma turns (x v : E) :
    turn 0 1 x v ^ 2 + turn 1 2 x v ^ 2 + turn 2 0 x v ^ 2 =
      ‖x‖^2 * ‖v‖^2-⟪x,v⟫^2 := by
  rw [norm3,norm3,dot3]
  unfold turn
  ring

end ThreeBody.Space.Binary.Path
end
end
