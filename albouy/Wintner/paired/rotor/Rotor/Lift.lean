module

public import Rotor.Target

@[expose] public section
noncomputable section
namespace Rotor
open Set Filter Topology Tilt VelocityTriangle
open scoped Matrix
variable {ι : Type} {e : Fin 4 ≃ ι} {b : Bool} {m M : ι → ℝ}
  {q v : ℝ → Four.Row ι ℝ} {I : Set ℝ} {d f n X Y Z : V ℝ}
  {x y z r : Four.Row ι ℝ} {s t a w c h J : ℝ}

open Outbound ParabolicEscape VelocityTriangle.Facing
variable {D W : ℝ}

/-- Retain the unit-height conclusion of the reflection construction. -/
lemma mirror_lift (p:0<a) (q:0<c) (x:0<D) (y:0<W) :
    ∃ (T:ℝ) (u v:ℝ→Chart),
      Future ![a,a,c,c] T (fun t=>points (c/(a+c)) (u t)) (fun t=>points (c/(a+c)) (v t))
        (points (c/(a+c)) (triangle D W)) ∧
      (∀ t∈Ioi T,0<u t 0 ∧ 0<u t 2) ∧ Tendsto (fun t=>u t 4) atTop (𝓝 1) := by
  obtain ⟨u,v,h⟩:=layout p c x y
  have h₂:∀ᶠ t in atTop, 0<u t 2 := by
    have w:=tendsto_pi_nhds.mp h.linear 2
    filter_upwards [eventually_gt_atTop 0,w.eventually (lt_mem_nhds x)] with t i j
    exact pos_of_mul_pos_right j (inv_nonneg.mpr i.le)
  have z:=h.height.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))
  obtain ⟨T,P⟩:=eventually_atTop.1 <|
    (eventually_gt_atTop (0:ℝ)).and (h.rising.and (z.and (h₂.and (h.speed.and h.accel))))
  have i (t:ℝ) (j:t∈Ioi T) : 0<u t 0 := (P t (le_of_lt j)).2.1
  have k (t:ℝ) (j:t∈Ioi T) : 0<u t 4 := (P t (le_of_lt j)).2.2.1
  have b (t:ℝ) (j:t∈Ioi T) : 0<u t 2 := (P t (le_of_lt j)).2.2.2.1
  let z:=c/(a+c)
  have w:Continuous (points z):=(flatMap z).continuous_of_finiteDimensional
  refine ⟨T,u,v,⟨(P T le_rfl).1,?_,fun t j=>planar (k t j) _,
    seen _ y h.linear (eventually_gt_atTop _) i k,?_,w.continuousAt.tendsto.comp h.slope⟩,fun t j=>⟨i t j,b t j⟩,h.height⟩
  · refine ⟨?_,isOpen_Ioi,isPreconnected_Ioi,fun t j=>distinct (i t j) (b t j) (k t j) _,
      fun t j=>points_deriv _ (P t (le_of_lt j)).2.2.2.2.1,?_⟩
    · intro l
      fin_cases l <;> simp <;> assumption
    · intro t j
      rw [forces (i t j) (b t j) p q]
      exact points_deriv _ (P t (le_of_lt j)).2.2.2.2.2
  · exact (w.continuousAt.tendsto.comp h.linear).congr' <|
      Eventually.of_forall fun t=>(flatMap z).map_smul t⁻¹ (u t)

variable [Fintype ι] [DecidableEq ι]
lemma Frame.one_mirror (u : Frame e true r a w d f n)
    (p : ∀ i,0<M i) (s : M (e 2)=M (e 3)) (c : M (e 0)=M (e 1)) :
    Target M e true r n 1 := by
  obtain ⟨T,X,Y,P,W,h⟩:=mirror_lift (p (e 0)) (p (e 2)) u.axial u.speed
  have g:M ∘ e=![M (e 0),M (e 0),M (e 2),M (e 2)] := by
    funext i
    fin_cases i <;> simp [s,c]
  rw [←g] at P
  let z:=M (e 2)/(M (e 0)+M (e 2))
  let c:=r (e 0)+(z*w) • f
  have F:=Future.label e (P.rotate u.basis c)
  have i:transport e (push d f n c (points z (triangle a w)))=r := by
    funext i
    obtain ⟨v,rfl⟩:=e.surjective i
    have f₀:w • f+a • d=r (e 2)-r (e 0):=(add_comm _ _).trans u.first.symm
    have j:w • f-a • d=r (e 3)-r (e 0):=u.other.symm
    rw [labelled,VelocityTriangle.transverse,f₀,j,sub_add_cancel,sub_add_cancel]
    fin_cases v <;> simp [u.same]
  rw [i] at F
  refine ⟨_,_,_,F,?_,?_⟩
  · intro v k
    rw [reading_transport,reading_push _ u.basis,reading_reflection]
    have m:=mul_pos (mul_pos (by norm_num : (0:ℝ)<2) (W v k).1) (W v k).2
    simp [m.ne']
  · apply h.congr'
    filter_upwards with t
    rw [height_push e u.basis]
    simp [points]
    ring

lemma Frame.one (u : Frame e b r a w d f n) (p : ∀ i,0<M i)
    (s : M (e 2)=M (e 3)) (c : b=true → M (e 0)=M (e 1)) :
    Target M e b r n 1 := by
  cases b
  · exact u.one_half p s
  · exact u.one_mirror p s (c rfl)

end Rotor
