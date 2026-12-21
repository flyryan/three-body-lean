module

public import LineBridge.Ratios

@[expose] public section
noncomputable section
namespace LineBridge
open scoped Matrix Classical

open Four LinePencil LineSign
open LineSign.Pencil (atPoint)
variable {U V : ℝ}

open Strait Beam

/-- Change of units for the masses and for the free transverse speed column. -/
def mass (U V : ℝ) (i : Label) := (size U V^3/scale U V)*ray U V i
def T (U V : ℝ) (i : Label) := (size U V/bump U V)*Y U V i
def factor (U V : ℝ) (b : ℕ) := size U V/(scale U V*bump U V^b)
def B (U V : ℝ) (b : ℕ) := moment (mass U V) (X U V) (T U V) b

lemma Site.chart (h : Site U V) :
    LineMoment.Chart (X U V) (Y U V) U V (xp U V) (xq U V) 1 0 :=
  ⟨⟨h.left,h.pos,.inl h.xp_ne⟩,one_pos,by simp [X],by simp [X],by simp [X],
    by simp [Y],by simp [Y],by simp [Y]⟩

lemma rel_scale {x y : Label→ℝ} (i j : Label) (s : ℝ) :
    rel x (fun k=>s*y k) i j=s*rel x y i j := by rw [rel,rel,←mul_sub,mul_div_assoc]

lemma pull_scale {m x : Label→ℝ} (i j : Label) (s : ℝ) :
    pull (fun k=>s*m k) x i j=s*pull m x i j := by simp only [pull,mul_assoc]

lemma Site.B_val (h : Site U V) (b : ℕ) (i : Label) :
    B U V b i=factor U V b*response U V b i := by
  have g:=size_pos h.left h.pos
  have t:=h.bump_pos
  have l:=h.scale_pos
  have k : response U V b i=size U V^(2+b)*moment (ray U V) (X U V) (Y U V) b i := by
    simpa only [response,one_mul] using (physical (m:=ray U V) h.chart b i).symm
  rw [k,←mul_assoc]
  have e : factor U V b*size U V^(2+b)=
      (size U V^3/scale U V)*(size U V/bump U V)^b := by
    rw [factor,div_pow,pow_add];field_simp
  rw [e]
  simp only [B,moment,mean,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold T mass
  rw [rel_scale,pull_scale,mul_pow]
  ring

lemma Site.B_row (h : Site U V) (b : ℕ) :
    B U V b=(fun i=>factor U V b*response U V b i) := funext (h.B_val b)

lemma shift_scale (a : ℝ) (x : Label→ℝ) :
    shift (fun i=>a*x i)=a*shift x := (mul_sub a _ _).symm

lemma defect_scale (a : ℝ) (x : Label→ℝ) :
    defect U (fun i=>a*x i)=a*defect U x := by unfold defect;ring

lemma measure_scale (a : ℝ) (x w : Label→ℝ) :
    measure w (fun i=>a*x i)=a*measure w x := by unfold measure;ring

def depth (U V : ℝ) := -(factor U V 3*row3 U V)

lemma Site.depth_ne (h : Site U V) : depth U V≠0 := by
  have t:=h.bump_pos
  have s:=h.scale_pos
  have d:=size_pos h.left h.pos
  apply neg_ne_zero.mpr
  exact mul_ne_zero (by unfold factor; positivity) h.row3_ne

def tip (U V : ℝ) := size U V/bump U V*xp U V

lemma Site.tip_ne (h : Site U V) : tip U V≠0 :=
  mul_ne_zero (div_ne_zero (size_pos h.left h.pos).ne' h.bump_pos.ne') h.xp_ne

end LineBridge
