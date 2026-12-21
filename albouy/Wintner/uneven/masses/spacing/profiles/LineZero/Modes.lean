module

public import LineZero.Roots

@[expose] public section
noncomputable section
namespace LineZero
open scoped Matrix Classical
open Four Beam LineGuard Strait
variable {m X Y Z : Label → ℝ} {u v t s l n k : ℝ}
open EqualStep LineBasis


local notation "X₀" => (sites u v)
local notation "M₀" => (gravity m X₀)

lemma eigen (h : admits m u v t) :
    ∃ n i : ℝ,M₀ (shape 1 t)=i • X₀+(-n) • shape 1 t := by
  let w:=M₀ (shape 1 t)
  have z : w 0=0 := act_fix ..
  have g : bracket X₀ (shape 1 t) w=0:=h
  rw [bracket_eq] at g
  change (2-0)*((1-0)*(w 3-w 0)-(t-0)*(w 2-w 0))+
    (u-0)*((t-0)*(w 1-w 0)-(0-0)*(w 3-w 0))+
    (v-0)*((0-0)*(w 2-w 0)-(1-0)*(w 1-w 0))=0 at g
  rw [z] at g
  refine ⟨w 1/2*u-w 2,w 1/2,?_⟩
  change w=_
  funext i
  fin_cases i <;> simp [sites,shape,z]
  linear_combination g/2

lemma different (p : 0<m 3) (a : 2<u) (b : u<v) (f : t≠s) {i j : ℝ}
    (h : M₀ (shape 1 t)=i • X₀+(-n) • shape 1 t)
    (k₁ : M₀ (shape 1 s)=j • X₀+(-k) • shape 1 s) : n≠k := by
  rintro rfl
  have q : shape 1 t=shape 1 s+(t-s) • shape 0 1 := by
    funext i
    fin_cases i <;> simp [shape]
  rw [q,map_add,map_smul,k₁] at h
  have r:=congrArg (fun w=>bracket X₀ (shape 0 1) w) h
  simp only [bracket_add₃,bracket_scale₃,swapped,swapped',mul_zero,zero_add,add_zero] at r
  exact mul_ne_zero (sub_ne_zero.mpr f) (tip_negative p a b).ne (by
    unfold LineGuard.bend
    linear_combination r)

lemma same_angle (m X Y : Label→ℝ) :
    LineBasis.defect m X Y=bracket X Y (pair m X Y Y) := by
  let f:=accel m (LineGuard.tilt X Y) Y
  have e : moment m X Y 2=f:= by
    funext i
    unfold f moment Strait.mean accel
    apply Finset.sum_congr rfl
    intro j _
    simp only [Strait.pull,LineGuard.tilt,baseEdges,Beam.rel]
    by_cases g:X j-X i=0
    · simp [g]
    field_simp
  rw [LineBasis.defect,e,bracket_eq,bracket_eq]
  have w (i : Label) : pair m X Y Y i=f i-f 0:=rfl
  simp only [w,sub_self,sub_zero]

end LineZero
