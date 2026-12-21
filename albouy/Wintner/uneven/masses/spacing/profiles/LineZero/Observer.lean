module

public import LineZero.Separation

@[expose] public section
noncomputable section
namespace LineZero
open scoped Matrix Classical
open Four Beam LineGuard Strait
variable {m X Y Z : Label → ℝ} {u v t s l n k : ℝ}
open LineSign LineJet LineBridge LinePencil
open LineSign.Pencil (atPoint)
variable {a b c d i j ρ ν : ℝ}


local notation "X₀" => (LinePencil.X a b)
local notation "T₀" => (LineBridge.T a b)
local notation "Z₀" => (LineBridge.Z a b)
local notation "M₀" => (gravity (LineBridge.mass a b) X₀)

lemma raw (e : LineBridge.Site a b) (Y : Label→ℝ) :
    column a b (M₀ Y) = column a b (Strait.mean (LineBridge.mass a b) X₀ (rel X₀ Y)) := by
  let f:=accel (LineBridge.mass a b) (baseEdges X₀) Y
  have d : f=Strait.mean (LineBridge.mass a b) X₀ (rel X₀ Y) := by
    funext i
    unfold f accel Strait.mean
    apply Finset.sum_congr rfl
    intro j _
    by_cases w : i=j
    · simp [w,Strait.pull]
    have h:=sub_ne_zero.mpr (e.separate.injective.ne (Ne.symm w))
    unfold baseEdges Strait.pull rel
    field_simp
  rw [←d]
  funext i
  change view a b i (f-(fun _=>f 0))=view a b i f
  rw [map_sub,show view a b i (fun _=>f 0)=0 from congrFun (common _) i,sub_zero]

lemma third_x (e : LineBridge.Site a b) : view a b .third (M₀ X₀)=0 := by
  have h : column a b (M₀ X₀)=column a b (B a b 0) := by
    rw [raw e]
    congr 1
    funext i
    unfold B moment Strait.mean
    apply Finset.sum_congr rfl
    intro j _
    by_cases g : i=j
    · simp [g,Strait.pull]
    have t:=sub_ne_zero.mpr (e.separate.injective.ne (Ne.symm g))
    rw [rel,div_self t]
    simp only [pow_zero]
  exact congrFun (h.trans (reading_origin e)) .third

lemma response_t (e : LineBridge.Site a b) :
    column a b (M₀ T₀)=triple (atPoint a b Pencil.z) (-atPoint a b Pencil.n) 0 := by
  rw [raw e,←reading_one e]
  simp only [B,moment,pow_one]

lemma third_z (e : LineBridge.Site a b) :
    view a b .third (M₀ Z₀)= -atPoint a b Pencil.k := by
  change column a b (M₀ Z₀) .third=_
  rw [raw e]
  have h : Strait.mean (LineBridge.mass a b) X₀ (rel X₀ Z₀)=mixed a b 0 := by
    simp only [mixed,pow_zero,one_mul]
  rw [h]
  exact last_zero e

lemma third_col (e : LineBridge.Site a b) (Y : Label→ℝ) :
    view a b .third (M₀ Y) = -atPoint a b Pencil.k * view a b .third Y := by
  have de : Y=(fun _=>Y 0)+column a b Y .first • X₀+column a b Y .second • T₀+
      column a b Y .third • Z₀ := by
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination e.line Y i
  have h : M₀ (fun _=>Y 0)=0:=by funext i;simp [gravity,act,accel]
  have r : view a b .third (M₀ T₀)=0 := congrFun (response_t e) .third
  conv => lhs;rw [de]
  simp only [map_add,map_smul,h,third_x e,r,third_z e,smul_eq_mul,mul_zero,zero_add]
  exact mul_comm _ _

end LineZero
