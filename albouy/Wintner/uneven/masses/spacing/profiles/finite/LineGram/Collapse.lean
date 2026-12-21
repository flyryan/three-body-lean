module

public import LineGram.Planes

@[expose] public section
namespace LineGram
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial LinePorts Finset
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


variable {F : Frame} {m : Col}
local notation "A" => F.params m
local notation "H" => pair m F.X

/-- The three projected tensors vanish in the quotient by the central axis. -/
structure Thin (F : Frame) (m : Col) : Prop where
  yy : ∃ a : ℝ,pair m F.X F.Y F.Y=a • F.X
  yz : ∃ a : ℝ,pair m F.X F.Y F.Z=a • F.X
  zz : ∃ a : ℝ,pair m F.X F.Z F.Z=a • F.X

lemma thin (h : Chart F m) (w : ¬LineVary.Live A) : Thin F m := by
  obtain ⟨_,a,d,p,l,e⟩:=not_not.mp w
  constructor
  · refine ⟨F.cx (H F.Y F.Y),?_⟩
    simpa only [a,zero_smul,add_zero] using h.square
  · refine ⟨F.cx (H F.Y F.Z),?_⟩
    simpa only [d,p,zero_smul,add_zero] using Chart.mixed F m
  · refine ⟨F.cx (H F.Z F.Z),?_⟩
    simpa only [l,e,zero_smul,add_zero] using Chart.last F m

lemma Thin.all (h : Thin F m) (a b : ℝ) :
    ∃ c : ℝ,H (a • F.Y + b • F.Z) (a • F.Y + b • F.Z)=c • F.X := by
  obtain ⟨i,r⟩:=h.yy
  obtain ⟨j,s⟩:=h.yz
  obtain ⟨k,t⟩:=h.zz
  have q : H F.Z F.Y=H F.Y F.Z := LineGuard.pair_comm ..
  refine ⟨a^2*i+2*a*b*j+b^2*k,?_⟩
  simp only [pair_add,pair_scale,map_add,map_smul,r,q,s,t]
  module

lemma Thin.eigen (h : Thin F m) (v : Chart F m)
    {y : Col} {i n : ℝ} (y₀ : y 0=0) (d : gravity m F.X y=i • F.X + (-n) • y) :
    bracket F.X y (H y y)=0 := by
  let a:=F.cx y
  let W:=F.cy y • F.Y+F.cz y • F.Z
  have g : y=a • F.X+W := by
    unfold W a
    rw [←add_assoc]
    exact F.based y y₀
  have e : gravity m F.X W=(i+a) • F.X+(-n) • y := by
    rw [show W=y-a • F.X by rw [g,add_sub_cancel_left],map_sub,map_smul,v.inward,d]
    module
  obtain ⟨c,r⟩:=h.all (F.cy y) (F.cz y)
  have b : H y y = c • F.X+(2*a) • ((i+a) • F.X+(-n) • y)+a^2 • (-F.X) := by
    conv => lhs; rw [g,square_translate,r,e,v.inward]
  rw [b,←neg_one_smul ℝ F.X]
  simp only [bracket_add₃,bracket_scale₃,swapped,swapped',mul_zero,add_zero]

end

end LineGram
