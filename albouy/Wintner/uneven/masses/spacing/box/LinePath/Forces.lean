module

public import LinePath.Residual

@[expose] public section
noncomputable section
namespace LinePath
open LineGuard LineSeries Four Set Filter Topology
open scoped Matrix Classical
variable {μ : Vec ℝ} {x y l a b δ t p g r : ℝ}
local notation "J₀" => (sites x y)
local notation "D₀" => (EqualStep.shape 1 t)
local notation "M₀" => (gravity μ J₀)
local notation "H₀" => (pair μ J₀)

def ledger (m : Vec ℝ) (j k w₀ β τ π : ℝ) :=
  template m (sites j k) (baseEdges (sites j k)) w₀ β τ π

lemma from_motion (h : Family μ x y l a b 1 t p g) (r : ℝ) :
    Meets (ledger μ x y l b t r) a (p-r) (g^2) := by
  apply meets h.scale
  intro n _ hn
  simpa only [LineOpen.inputs,ledger,one_mul] using LineOpen.vanishes h r one_ne_zero hn

lemma valid_lengths (i : 2<x) (j : x<y) :
    ValidSquare J₀ (ledger μ x y l b t p).sq := by
  intro u v huv
  change ((diff J₀ u v)^2)⁻¹ * _=1
  exact inv_mul_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr
    ((LineOpen.increasing i j).injective.ne huv.symm)))

lemma flat_frame (i : 2<x) (j : x<y) (bal : Balanced μ x y l) :
    Frame (ledger μ x y l 0 t p) True := by
  refine ⟨valid_lengths i j,⟨⟨-l,bal.grav⟩,?_⟩,?_,fun h=>(h trivial).elim⟩
  · change ∃ r s:ℝ, M₀ ((0:ℝ) • D₀)=r • J₀+s • ((0:ℝ) • D₀)
    exact ⟨0,0,by simp⟩
  · exact fun _=>zero_smul _ _

lemma tilt_frame (i : 2<x) (j : x<y) (bal : Balanced μ x y l) (bend0 : bend J₀ D₀ M₀=0) :
    Frame (ledger μ x y l (1/2) t 0) False := by
  refine ⟨valid_lengths i j,⟨⟨-l,bal.grav⟩,?_⟩,fun h=>h.elim,?_⟩
  · let W:=M₀ D₀
    have e:=frame_line (j₂:=x) (j₃:=y) (t:=t) W (act_fix ..) bend0
    refine ⟨1/2*(W 1/2), W 2-x*(W 1/2),?_⟩
    change M₀ ((1/2:ℝ) • D₀) = _ • J₀ + _ • ((1/2:ℝ) • D₀)
    rw [map_smul]
    exact (congrArg ((1/2:ℝ) • ·) e).trans (by module)
  · intro _
    change (0:ℝ) • J₀+D₀=(2:ℝ) • ((1/2:ℝ) • D₀)
    rw [zero_smul,zero_add,←mul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul]

end LinePath
