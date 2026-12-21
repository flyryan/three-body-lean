module

public import LinePorts.Transfer

@[expose] public section
namespace LinePorts
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


open LineBasis.Axes EqualStep

lemma metric {k : ℝ} (h : k≠0) (w : ℝ) (P L N : Jet) (i j : Label) :
    square (k^2) w P (res k⁻¹ L) N i j = EqualStep.metric w P L N i j := by
  have t : pc (k^2)*(pc k⁻¹)^2=1 := by
    rw [←map_pow,←map_mul,←mul_pow,mul_inv_cancel₀ h,one_pow,map_one]
  simp only [square,res,EqualStep.metric,←mul_sub,mul_pow,←mul_assoc,t,one_mul]

variable {F : Frame} {m : Col} {u v l k δ t p w : ℝ} {P L N : Jet} {J : Label→Label→PS}

lemma scale_mid (e : F.X=sites u v)
    (o : F.Y=p • F.X+shape δ t) (n : k≠0) :
    k⁻¹ • (fun i=>k*p*sites u v i+shape (k*δ) (k*t) i) = F.Y := by
  rw [o,e]
  funext i
  rcases LinePencil.labels i with rfl|rfl|rfl|rfl <;>
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,shape,Matrix.cons_val] <;>
    field_simp <;> ring

lemma normalized (e : F.X=sites u v)
    (o : F.Y=p • F.X+shape δ t) (n : k≠0) (b : l≠0)
    (g : Ledger m u v l l⁻¹ 0 (k*δ) (k*t) (k*p) w J P L N) :
    Record F (l⁻¹ • m) (k^2) w J P (res k⁻¹ L) N := by
  have s:=g.first
  have a:=table_res g.second k⁻¹
  have z:=g.third
  rw [inv_mul_cancel₀ b,←e] at s a z
  rw [show (fun i=>0*shape (k*δ) (k*t) i)=(0:Col) by funext; simp] at s
  have r:=scale_mid e o n
  rw [←e] at r
  rw [r,show (fun _ : Label=>(0:ℝ))=(0:Col) from rfl,smul_zero] at a
  refine ⟨s,a,z,?_,?_,?_⟩
  · rw [e];exact g.start
  · intro i j h
    rw [metric n]
    exact g.law i j h
  · rw [bracket_res,show bracket P L N=0 from g.flat,mul_zero]

end

end LinePorts
