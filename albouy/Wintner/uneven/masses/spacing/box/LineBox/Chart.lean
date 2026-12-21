module

public import LineBox.Closeness

@[expose] public section
noncomputable section
namespace LineBox
open LineGuard LineSeries LinePath Four Set Filter Topology
open scoped Matrix Classical
open LineCensus (radial defect radial_pos radial_neg draw)
variable {μ : Vec Ball} {m Y : Vec ℝ} {z : Vec ℤ} {r : ℕ}

def chart (μ U : Vec Ball) : Diagram :=
  let z:=μ 0 / count 195
  let k:=(U 1-U 0) / count 2
  let f (i : Label) := (U i-U 0)/k
  ⟨fun i=>μ i/z,gridBox (f 2) (f 3),cube k/z⟩

lemma normalized_order (h : StrictMono Y) :
    StrictMono (sites (atSite Y 2) (atSite Y 3)) := by
  have p : 0<step Y := div_pos (sub_pos.mpr (h (by decide : (0:Label)<1))) two_pos
  have w : StrictMono (atSite Y) := fun _ _ e=>
    div_lt_div_of_pos_right (sub_lt_sub_right (h e) _) p
  have one : atSite Y 1=2 := by
    unfold atSite step
    have e:=(sub_pos.mpr (h (by decide : (0:Label)<1))).ne'
    field_simp
  exact LineOpen.increasing (one ▸ w (by decide : (1:Label)<2)) (w (by decide : (2:Label)<3))

lemma normalized {U : Vec Ball} (a : Matches μ m) (b : Matches U Y) (h : StrictMono Y) :
    Describes (chart μ U) (mass m) (atSite Y 2) (atSite Y 3) (step Y ^ 3 / factor m) :=
  let z:=(a 0).div cover195
  let k:=((b 1).sub (b 0)).div cover2
  let f i:=((b i).sub (b 0)).div k
  ⟨fun i=>(a i).div z,pairedGrid (f 2) (f 3),normalized_order h,k.cub.div z⟩

def locate (μ : Vec Ball) (z : Vec ℤ) (r : ℕ) := chart μ (fun i=>window (z i) r)

theorem certified {a : Fin 2→ℤ} {b : Fin 3→ℤ} {w v : ℕ}
    (bound : Matches μ m) (p : ∀ i,0<m i) (s : StrictMono z)
    (u : ∀ i, within (attempt μ z i) r=true)
    (tests : Passes (locate μ z r) w v a b) : Checked m := by
  refine LinePath.check p fun Y h=>?_
  exact tests.sound (normalized bound (site_bound p h bound s u) h.1)

end LineBox
