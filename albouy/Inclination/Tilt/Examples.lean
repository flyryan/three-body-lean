module

public import Tilt.Test
public import Tilt.Existence

/-! Actual local motions exhibiting both kinds of right-angle symmetry
and a planar alternative, with masses 1,1,2 in all three examples. -/
@[expose] public section
noncomputable section
namespace Tilt.Examples
open Set
open scoped Matrix Real

def data : System := ⟨1,by norm_num,![1,1,2],by intro i; fin_cases i <;> norm_num⟩

def start (b : Bool) : Q ℝ := if b then
    ![![1,1,0],![-1,1,0],![0,-1,0]]
  else
    ![![1,1,0],![1,-1,0],![-1,0,0]]
def speed (b : Bool) : Q ℝ := if b then
    ![![0,0,1],![0,0,1],![0,0,-1]]
  else
    ![![0,0,1],![0,0,-1],![0,0,0]]
def flatSpeed : Q ℝ := ![![0,1,0],![0,-1,0],![0,0,0]]
def axis (b : Bool) : V ℝ := ![if b then 4 else 2,0,0]

theorem masses : (data.mass 0:ℝ) = 1 ∧ (data.mass 1:ℝ) = 1 ∧ (data.mass 2:ℝ) = 2 :=
  ⟨rfl,rfl,rfl⟩

theorem apart (b : Bool) : Apart (start b) := by
  intro i j ij e
  have p := congrFun e 0
  have q := congrFun e 1
  have bad := And.intro p (And.intro q ij)
  cases b <;> fin_cases i <;> fin_cases j <;> norm_num [start] at bad

theorem triangle (b : Bool) : plane (start b) ≠ 0 := by
  intro e
  have t := congrFun e 2
  cases b <;> norm_num [plane,start,cross_apply] at t

theorem cen (b : Bool) : data.centered (start b) = start b := by
  ext i j
  cases b <;> fin_cases j <;>
    norm_num [System.centered,System.center,System.aggregate,Fin.sum_univ_three,
      start,masses.1,masses.2.1,masses.2.2]

theorem vel (b : Bool) : data.centered (speed b) = speed b := by
  ext i j
  cases b <;> fin_cases j <;>
    norm_num [System.centered,System.center,System.aggregate,Fin.sum_univ_three,
      speed,masses.1,masses.2.1,masses.2.2]

theorem spin (b : Bool) : data.angular (start b) (speed b) = axis b := by
  rw [System.angular,cen,vel]
  ext i
  cases b <;> fin_cases i <;>
    norm_num [axis,System.spin,System.aggregate,Fin.sum_univ_three,start,speed,
      cross_apply,masses.1,masses.2.1,masses.2.2]

theorem reflection_or_turn (b : Bool) : Sym (axis b) b 0 1 (start b) ∧
    Sym (axis b) b 0 1 (speed b) := by
  constructor <;> intro k <;> funext j <;> cases b <;> fin_cases k <;> fin_cases j <;>
    norm_num [move,mirror,axis,start,speed,Matrix.vec3_dotProduct,Equiv.swap_apply_def]

theorem right (b : Bool) : ∃ I q v, (0:ℝ) ∈ I ∧ Physical data I q v ∧
    q 0 = start b ∧ v 0 = speed b ∧ ∀ t ∈ I, plane (q t) ≠ 0 ∧
      data.angular (q t) (v t) = axis b ∧ axis b ≠ 0 ∧
      Sym (axis b) b 0 1 (data.centered (q t)) ∧
      tilt (data.angular (q t) (v t)) (plane (q t)) = π/2 := by
  obtain ⟨I,q,v,u,p,a,c,n⟩ := data.launch _ (speed b) (apart b) (triangle b)
  have h : Sym (axis b) b 0 1 (data.centered (q 0)) ∧ Sym (axis b) b 0 1 (data.centered (v 0)) := by
    rw [a,c,cen,vel]
    exact reflection_or_turn b
  have g := p.centered.propagate u (show data.m 0 = data.m 1 from rfl) h.1 h.2
  refine ⟨I,q,v,u,p,a,c,?_⟩
  intro t ht
  have e : data.angular (q t) (v t) = axis b := by rw [p.conserved u ht,a,c,spin]
  refine ⟨n _ ht,e,?_,(g t ht).1,?_⟩
  · intro z
    have r := congrFun z 0
    cases b <;> norm_num [axis] at r
  rw [e]
  exact (g t ht).1.right (by decide)

theorem planar : ∃ I q v, (0:ℝ) ∈ I ∧ Physical data I q v ∧
    q 0 = start true ∧ v 0 = flatSpeed ∧ ∀ t ∈ I, plane (q t) ≠ 0 ∧
      data.angular (q t) (v t) ≠ 0 ∧ tilt (data.angular (q t) (v t)) (plane (q t)) = 0 := by
  obtain ⟨I,q,v,u,p,a,c,n⟩ := data.launch _ flatSpeed (apart true) (triangle true)
  have dc : data.centered flatSpeed = flatSpeed := by
    ext i j
    fin_cases j <;>
      norm_num [System.centered,System.center,System.aggregate,Fin.sum_univ_three,
        flatSpeed,masses.1,masses.2.1,masses.2.2]
  have g : data.angular (q 0) (v 0) = ![0,0,2] := by
    rw [a,c,System.angular,cen,dc]
    ext i
    fin_cases i <;>
      norm_num [System.spin,System.aggregate,Fin.sum_univ_three,start,flatSpeed,
        cross_apply,masses.1,masses.2.1,masses.2.2]
  have nz : data.angular (q 0) (v 0) ≠ 0 := fun e =>
    two_ne_zero (α:=ℝ) (congrFun (g.symm.trans e) 2)
  have ok : Test data (q 0) (v 0) 0 := by
    apply Or.inl
    rw [g,a,c,cen,dc]
    refine ⟨rfl,?_,?_⟩ <;> funext i <;> fin_cases i <;> norm_num [comp,start,flatSpeed]
  refine ⟨I,q,v,u,p,a,c,fun t h => ⟨n t h,?_,(p.iff_test u nz (n _ u)).mpr ok t h (n t h)⟩⟩
  rw [p.conserved u h]
  exact nz

end Tilt.Examples
