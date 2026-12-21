module

public import LinePorts.Table

@[expose] public section
namespace LinePorts
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


def observe (v : Cov) (P : Jet) : PS :=
  PowerSeries.mk (fun n=>v (rowAt P n))

@[simp] lemma cf_read (v : Cov) (P : Jet) (n : ℕ) :
    cf n (observe v P)=v (rowAt P n) := PowerSeries.coeff_mk n _

lemma read_sub (v : Cov) (P : Jet) (h : Flat v) (x : PS) (n : ℕ) :
    v (fun i=>cf n (P i-x))=cf n (observe v P) := by
  simp only [map_sub]
  change v (rowAt P n-(fun _=>cf n x))=_
  rw [map_sub,h,sub_zero,cf_read]

namespace Frame
variable (F : Frame)

def resolve (P : Jet) : Triple PS :=
  ⟨observe F.cx P,observe F.cy P,observe F.cz P⟩

def unit (J : Label→Label→PS) : Edge → PS :=
  edges (fun i j=>pc (|F.X j-F.X i|^3) * J i j)

def run (J : Label→Label→PS) (P L N : Jet) : Flight Edge ℝ :=
  ⟨F.resolve P,F.resolve L,F.resolve N,F.unit J⟩

lemma project (P : Jet) (i : Label) :
    P i-P 0 = pc (F.X i)*observe F.cx P + pc (F.Y i)*observe F.cy P +
      pc (F.Z i)*observe F.cz P := by
  apply PowerSeries.ext
  intro n
  simp only [map_sub,map_add,PowerSeries.coeff_C_mul,cf_read]
  change rowAt P n i - rowAt P n 0 = _
  rw [F.line]
  ring1

lemma on_pair (P : Jet) (m : Col) (i : Edge) :
    let j:=i.val.1
    let k:=i.val.2
    pc (F.X k-F.X j)*lane (F.table m) (F.resolve P) i = P k-P j := by
  rcases i with ⟨⟨j,k⟩,h⟩
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_C_mul,map_sub]
  simp only [lane,table,edges,resolve,PowerSeries.coeff_C_mul,cf_read,map_add]
  change (F.X k-F.X j)*(F.cx _ + F.slope _ _ _ * F.cy _ + F.slope _ _ _ * F.cz _) =
    rowAt P n k - rowAt P n j
  rw [←F.slope_eq _ h]
  unfold slope
  exact mul_div_cancel₀ _ (sub_ne_zero.mpr (F.inj.ne (Ne.symm h)))

end Frame

end

end LinePorts
