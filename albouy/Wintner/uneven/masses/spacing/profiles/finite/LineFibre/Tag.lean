module

public import LineFibre.Spread

@[expose] public section
namespace LineFibre
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial LinePorts EqualStep
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


open Tilt Horizon Set Filter Topology Strait
variable {m : Col} {I : Set ℝ} {Q V₀ : ℝ → Row Label ℝ} {U B : Row Label ℝ}
  {x y z : Tilt.V ℝ} {α γ u v ν σ p δ t l ω : ℝ}

open LineNormal LineCensus

/-- Read twice the ratio of two limiting edge lengths after normalization. -/
def ratio (π : Order) (U : Row Label ℝ) :=
  2*len (U (π 2)-U (π 0))/len (U (π 1)-U (π 0))

def tag (π : Order) (w : PathPair) := ratio π (limUnder atTop (atScale w.1))

lemma transformed (π : Order) (S : Shift) (r : ℝ) (d : 2<r) :
    ratio π (S.vel (rowOf π r))=r := by
  have h (i j : Label) :
      len (S.vel (rowOf π r) (π i)-S.vel (rowOf π r) (π j))=
        S.c⁻¹*|LineGuard.sites r (r+2) i-LineGuard.sites r (r+2) j| := by
    rw [Shift.vel,Shift.send,Shift.send,add_sub_add_right_eq_sub,←smul_sub,←map_sub,
       norm_scale _ (inv_pos.mpr S.pos),S.rigid,rowOf,axis_edge]
    simp
  rw [ratio,h,h]
  change 2*(S.c⁻¹ * |r-0|)/(S.c⁻¹ * |2-0|)=r
  rw [sub_zero,sub_zero,abs_of_pos (by linarith : 0<r),abs_of_pos (by norm_num : (0:ℝ)<2)]
  have n:=S.pos
  field_simp

lemma read_tag {π : Order} {r : ℝ} {w z : PathPair} (d : 2<r)
    (c : Changing m (rowOf π r) w) (a : Matches w.1 w.2 z.1 z.2) :
    tag π z=r := by
  obtain ⟨_,s,_,_⟩:=c
  obtain ⟨B,l⟩:=s.constant
  obtain ⟨S,b⟩:=a
  have f : Tendsto (atScale z.1) atTop (𝓝 (S.vel (rowOf π r))) := by
    apply (LineNormal.scaled (S.data l)).congr'
    filter_upwards [b] with t h
    rw [atScale,atScale,h.1]
  rw [tag,f.limUnder_eq,transformed π S r d]

end

end LineFibre
