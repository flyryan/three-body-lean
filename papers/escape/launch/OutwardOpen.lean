import OutwardLevel

/-! Stability under arbitrary small perturbations of the twelve relative
coordinates, at fixed physical data and with the same two bounds. -/
namespace Three.Outward
noncomputable section
open RealPhase Filter Topology ImpulseSieve

private lemma edges {α : Type} {l : Filter α} {P : α → Edge → Prop}
    (h : ∀ e, ∀ᶠ x in l, P x e) : ∀ᶠ x in l, ∀ e, P x e := by
  filter_upwards [h .x,h .y,h .z] with x a b c e
  cases e <;> assumption

private lemma box_open {a : ℝ} {v : Point} (h : Margins v a) :
    ∀ᶠ w in 𝓝 v, Margins w a := by
  have x (i) : ContinuousAt (fun w => edgeAt w .x i) v := by
    simp only [at_x]; exact (continuous_apply _).continuousAt
  have y (i) : ContinuousAt (fun w => edgeAt w .y i) v := by
    simp only [at_y]; exact (continuous_apply _).continuousAt
  have u (i) := (x i).abs.add (continuousAt_const (y := a))
  have b := (y 0).abs.add (continuousAt_const (y := a))
  have r := (x 0).sub (continuousAt_const (y := a))
  have s := (y 1).sub (continuousAt_const (y := a))
  filter_upwards [continuousAt_const.eventually_lt (x 0) h.x,
    continuousAt_const.eventually_lt (y 1) h.y,
    ((u 1).mul b).eventually_lt (r.mul s) h.minor,
    ((((u 0).pow 2).add ((u 1).pow 2)).add ((u 2).pow 2)).eventually_lt (s.pow 2) h.speeds]
    with w i j k l
  exact ⟨i,j,k,l⟩

theorem isOpen_test (m : Data) (d a : ℝ) :
    IsOpen {x : Point × Point | Test m x.1 x.2 d a} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x h
  change Test m x.1 x.2 d a at h
  have col (e : Edge) (i : Fin 3) : Continuous (fun q => edgeAt q e i) := by
    cases e <;> simp only [at_z,Pi.add_apply,at_x,at_y] <;> fun_prop
  have away : ∀ᶠ y in 𝓝 x, ∀ e, ∃ i, d < edgeAt y.1 e i ∧ d+2*a < edgeAt y.2 e i := by
    apply edges
    intro e
    obtain ⟨i,r,s⟩ := h.start.away e
    filter_upwards [continuousAt_const.eventually_lt ((col e i).comp continuous_fst).continuousAt r,
      continuousAt_const.eventually_lt ((col e i).comp continuous_snd).continuousAt s] with y u w
    exact ⟨i,u,w⟩
  have rate (e : Edge) : Continuous (fun q => speed q e) := by
    have k (i) := (col e i).mul (col e i)
    exact ((k 0).add (k 1)).add (k 2)
  have sides : ∀ᶠ y in 𝓝 x, ∀ e, speed y.1 (Axial.left e) ≠ speed y.1 (Axial.right e) := by
    apply edges
    intro e
    exact ((rate _).comp continuous_fst).continuousAt.ne_iff_eventually_ne
      ((rate _).comp continuous_fst).continuousAt |>.mp (h.scalene e)
  have space : Continuous (fun y : Point × Point => pole y.1 ⋆₃ edgeAt y.2 .y) := by
    simp [pole,cross,dot3,at_x,at_y]
    fun_prop
  change ∀ᶠ y in 𝓝 x, Test m y.1 y.2 d a
  filter_upwards [away,continuousAt_snd.eventually (box_open h.box),
    space.continuousAt.eventually_ne h.spatial,sides] with y i j k l
  exact ⟨⟨h.start.gap,h.start.budget,h.start.force,i⟩,j,k,l⟩

end
end Three.Outward
