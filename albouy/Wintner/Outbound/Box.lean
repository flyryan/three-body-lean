module

public import Horizon.Symmetric

@[expose] public section
noncomputable section
namespace Outbound
open Set Filter Topology Polynomial

open Metric MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
  {u b c : E} {F : E → E} {h k : ℝ → E} {a d s t : ℝ}

def UnitPath (h : ℝ → E) := Continuous h ∧ ∀ t,‖h t‖≤1

theorem confined (a₀ : 0<a) (T : (ℝ → E) → ℝ → E)
    (M : ∀ h, UnitPath h → ContinuousOn (T h) (Icc 0 a) ∧ ∀ s∈Icc 0 a, ‖T h s‖≤1)
    (L : ∀ h k, UnitPath h → UnitPath k → ∀ d, 0≤d → (∀ t,dist (h t) (k t)≤d) →
      ∀ s∈Icc 0 a, dist (T h s) (T k s)≤(1/2:ℝ)*d) :
    ∃ h, UnitPath h ∧ ∀ s∈Icc 0 a,h s=T h s := by
  let J := Icc (0:ℝ) a
  let X := C(↥J,E)
  let B := closedBall (0:X) 1
  let ext (f : ↥B) := IccExtend a₀.le (⇑f.val)
  have good (f : ↥B) : UnitPath (ext f) := by
    refine ⟨continuous_IccExtend_iff.mpr (map_continuous f.val),?_⟩
    have g : ‖f.val‖≤1 := mem_closedBall_zero_iff.mp f.property
    intro t
    exact (f.val.norm_le zero_le_one).mp g (projIcc _ _ a₀.le t)
  let S (f : ↥B) : X := ⟨J.domRestrict (T (ext f)),
    continuousOn_iff_continuous_domRestrict.mp (M _ (good f)).1⟩
  let R (f : ↥B) : ↥B := ⟨S f,mem_closedBall_zero_iff.mpr <|
    ((S f).norm_le zero_le_one).mpr fun t => (M _ (good f)).2 _ t.property⟩
  have con : ContractingWith (1/2) R := by
    refine ⟨by norm_num,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro f g
    push_cast
    change dist (S f) (S g) ≤ _ * dist f.val g.val
    apply (ContinuousMap.dist_le (by positivity : 0 ≤ (1/2:ℝ)*dist f.val g.val)).mpr
    intro t
    exact L _ _ (good f) (good g) _ dist_nonneg
      (fun z => ContinuousMap.dist_apply_le_dist (projIcc _ _ a₀.le z)) t t.property
  let _ : Nonempty ↥B := ⟨⟨0,mem_closedBall_self zero_le_one⟩⟩
  let _ : CompleteSpace ↥B := (isClosed_closedBall (x:=(0:X)) (ε:=1)).completeSpace_coe
  let f := ContractingWith.fixedPoint R con
  have eq : S f=f.val := congrArg Subtype.val con.fixedPoint_isFixedPt
  refine ⟨ext f,good f,fun s hs => ?_⟩
  rw [show ext f s=f.val ⟨s,hs⟩ from IccExtend_of_mem _ _ hs]
  exact congrArg (fun v : X=> v ⟨s,hs⟩) eq.symm

end Outbound
