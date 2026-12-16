module

public import ThreeBody.SpatialMassProbePhysical

/-! # Counting all unordered splits that require order eighteen -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace MassProbe
open Rarity.Arc Rarity.Opt Rarity.MassBand
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}
variable {m D X R : ℝ}

variable {l u : ℕ}

def Possible (G q w : ℝ) (n j : ℕ) : Prop :=
  2*j≤n ∧ ∃ M : Masses, M.G=G ∧ M.m₁=q*((n:ℝ)*w) ∧ M.m₂=(j:ℝ)*w ∧
    M.m₃=((n-j:ℕ):ℝ)*w ∧ price M 18

/-- Possible shares are counted once, with the smaller mass first. -/
def choices (G q w : ℝ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n+1)).filter (Possible G q w n)

theorem Fence.splits (g : Fence q n l u) (hg : 0<G) (hw : 0<w) (hq : 1≤q) :
    choices G q w n=Finset.Icc l u := by
  classical
  ext j
  rw [choices,Finset.mem_filter,Finset.mem_Icc]
  have hn := g.positive
  have hl := g.starts
  have hu := g.ends
  constructor
  · rintro ⟨_,hj,M,_,ha,hb,hc,hd⟩
    exact (g.all_masses hj hw hq ha hb hc).2.mp hd
  rintro ⟨hs,ht⟩
  have hp : 0<j := by omega
  have hv : 0<n-j := by omega
  have hq' := zero_lt_one.trans_le hq
  have hj : 2*j≤n := by omega
  let P : Masses := ⟨q*((n:ℝ)*w),(j:ℝ)*w,((n-j:ℕ):ℝ)*w,G,
    by positivity,by positivity,by positivity,hg⟩
  exact ⟨Finset.mem_range.mpr (by omega),hj,P,rfl,rfl,rfl,rfl,
    (g.all_masses (M:=P) hj hw hq rfl rfl rfl).2.mpr ⟨hs,ht⟩⟩

theorem Fence.count (g : Fence q n l u) (hg : 0<G) (hw : 0<w) (hq : 1≤q) :
    (choices G q w n).card=u+1-l := by
  rw [g.splits hg hw hq,Nat.card_Icc]

end MassProbe
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
