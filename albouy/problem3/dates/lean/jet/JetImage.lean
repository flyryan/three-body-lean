import JetSheet
import JetInverse

/-! Surjectivity for the last eight coordinates with all seven preceding
outputs fixed, on one exact energy-spin level and on nearby levels. -/
namespace Three.OneJet
noncomputable section
open RealPhase RealPhase.Data Set Filter Topology

abbrev Level := ℝ × V ℝ
def base : Level := (148343/60, ![180,90,0])
def shell (l : Level) := data.shell l.1 l.2
def Rich (l : Level) := l.2 ≠ 0 ∧ ∃ y, rows '' shell l ∈ 𝓝 y

private def slot (j : Fin 8) : Slot := ⟨7+j.val,by omega⟩
private def factor (j : Fin 8) : ℝ := 216000^j.val * 6
private lemma nz (j : Fin 8) : factor j ≠ 0 := by unfold factor; positivity
private def target (l : Level) (y : Values) : Row ℝ :=
  let u (j : Fin 8) := factor j * y j
  ![3600,3600,3600,360*l.1,6*l.2 0,6*l.2 1,6*l.2 2,
    u 0,u 1,u 2,u 3,u 4,u 5,u 6,u 7]
private def start : Values := fun j => run outputs (real seed) (slot j) / factor j

private lemma center : target base start = run outputs (real seed) := by
  have a (j : Fin 8) : target base start (slot j) = run outputs (real seed) (slot j) := by
    have b : target base start (slot j) = factor j * start j := by fin_cases j <;> rfl
    rw [b,start,mul_div_cancel₀ _ (nz j)]
  funext i
  fin_cases i
  · change 3600 = Expr.read _ (outputs 0)
    rw [cast_read,show Expr.read seed (outputs 0) = 3600 by decide +kernel]; norm_num
  · change 3600 = Expr.read _ (outputs 1)
    rw [cast_read,show Expr.read seed (outputs 1) = 3600 by decide +kernel]; norm_num
  · change 3600 = Expr.read _ (outputs 2)
    rw [cast_read,show Expr.read seed (outputs 2) = 3600 by decide +kernel]; norm_num
  · change 360 * (148343/60) = Expr.read _ (outputs 3)
    rw [cast_read,show Expr.read seed (outputs 3) = 890058 by decide +kernel]; norm_num
  · change 6 * 180 = Expr.read _ (outputs 4)
    rw [cast_read,show Expr.read seed (outputs 4) = 1080 by decide +kernel]; norm_num
  · change 6 * 90 = Expr.read _ (outputs 5)
    rw [cast_read,show Expr.read seed (outputs 5) = 540 by decide +kernel]; norm_num
  · change 6 * 0 = Expr.read _ (outputs 6)
    rw [cast_read,show Expr.read seed (outputs 6) = 0 by decide +kernel]; norm_num
  · exact a 0
  · exact a 1
  · exact a 2
  · exact a 3
  · exact a 4
  · exact a 5
  · exact a 6
  · exact a 7

private lemma hit {l : Level} {y : Values} {x : Row ℝ} (p : positive x)
    (b : run outputs x = target l y) : y ∈ rows '' shell l := by
  have s := sheet p (congrFun b 0) (congrFun b 1) (congrFun b 2)
  refine ⟨snap x,⟨s.valid,?_,?_⟩,?_⟩
  · have e : run outputs x 3 = 360*l.1 := congrFun b 3
    exact mul_left_cancel₀ (by norm_num : (360:ℝ) ≠ 0) (s.energy.symm.trans e)
  · have e := spin_read x
    rw [b] at e
    funext i
    apply mul_left_cancel₀ (by norm_num : (6:ℝ) ≠ 0)
    fin_cases i
    · exact (congrFun e 0).symm
    · exact (congrFun e 1).symm
    · exact (congrFun e 2).symm
  funext j
  apply mul_left_cancel₀ (nz j)
  have u : run outputs x (slot j) = Expr.read x (jet j.val) := by fin_cases j <;> rfl
  have v : target l y (slot j) = factor j * y j := by fin_cases j <;> rfl
  exact (s.readings j).symm.trans (u.symm.trans ((congrFun b _).trans v))

theorem nearby : ∀ᶠ l in 𝓝 base, Rich l := by
  have pos : ∀ᶠ x in 𝓝 (real seed), positive x := by
    have entry (i : Slot) (h : 0 < seed i) : ∀ᶠ x in 𝓝 (real seed), 0 < x i :=
      continuousAt_const.eventually_lt (continuous_apply i).continuousAt (by
        change (0:ℝ) < (seed i : ℝ); exact_mod_cast h)
    exact (entry 12 (by decide)).and ((entry 13 (by decide)).and (entry 14 (by decide)))
  have open_image : run outputs '' {x | positive x} ∈ map (run outputs) (𝓝 (real seed)) :=
    image_mem_map pos
  rw [full.open_map,← center] at open_image
  have ct : Continuous (fun z : Level × Values => target z.1 z.2) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [target,Matrix.cons_val_zero,
      Fin.zero_eta,Fin.reduceFinMk] <;> fun_prop
  have k : ∀ᶠ z : Level × Values in 𝓝 (base,start), z.2 ∈ rows '' shell z.1 := by
    filter_upwards [ct.continuousAt (x:=(base,start)) open_image] with z hz
    obtain ⟨x,p,b⟩ := hz
    exact hit p b
  have nn : base.2 ≠ 0 := fun h => absurd (congrFun h 0) (by norm_num [base])
  filter_upwards [k.curry_nhds,continuousAt_snd.eventually_ne nn] with l j n
  exact ⟨n,start,j⟩

theorem rich : Rich base := nearby.self_of_nhds

end
end Three.OneJet
