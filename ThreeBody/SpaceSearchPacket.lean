module

public import ThreeBody.SpaceSearchPositions

/-! # A finite input format and an executable validator with rational output -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Search

/-- One serializable certificate. The only coefficient table has dimensions
N by 26. The target time and the second and third mass fractions are included
at the precision specified by the box. -/
structure Packet where
  box : Box
  time : ℚ
  coeff : Fin box.N → Vector
  f : ℚ
  g : ℚ

def Packet.data (p : Packet) : Oracle where
  time _ := p.time
  coeff _ m := if h : m < p.box.N then p.coeff ⟨m,h⟩ else 0

def Packet.validate (p : Packet) (ε : ℚ) : Bool := check p.data ε p.box

def Packet.output (p : Packet) : Positions := positions p.data p.box p.f p.g

def Packet.verify (p : Packet) (ε : ℚ) : Option Positions :=
  if p.validate ε then some p.output else none

structure Packet.AccurateFor (p : Packet) (M : Masses) (a : ℕ → Sphere) (T : ℝ) : Prop where
  time : |T - (p.time:ℝ)| ≤ (noise p.box.k:ℝ)
  coeff : ∀ m : Fin p.box.N, ∀ i,
    |sample (a m.val) i - (p.coeff m i:ℝ)| ≤ (noise p.box.k:ℝ)
  mass : FractionsAt M p.box.k p.f p.g

variable {v : ℝ → Sphere} {a : ℕ → Sphere} {T : ℝ}
  {o : Oracle} {b : Box} {ε : ℚ}

variable {p : Packet} {M : Masses} {x : Positions}

lemma Packet.AccurateFor.toAt (hp : p.AccurateFor M a T) :
    AccurateAt p.data a T p.box := by
  refine ⟨hp.time,fun m hm i => ?_⟩
  simpa [data,hm] using hp.coeff ⟨m,hm⟩ i

lemma Packet.verify_iff : p.verify ε = some x ↔ p.validate ε = true ∧ p.output = x := by
  simp [verify]

theorem Packet.verified (ok : p.verify ε = some x) (hp : p.AccurateFor M a T)
    (D : DiskData v a) :
    (∃! u, |u| < 1 ∧ stamp (v u) = T) ∧
    ∀ u, |u| < 1 → stamp (v u) = T →
      (p.box.l:ℝ) < u ∧ u < (p.box.r:ℝ) ∧
      ‖projected M (v u) - realize x‖ < (ε:ℝ) := by
  obtain ⟨hv,rfl⟩ := Packet.verify_iff.mp ok
  change check p.data ε p.box = true at hv
  have h := hp.toAt
  refine ⟨unique_parameter hv h D,fun u hu ht => ?_⟩
  obtain ⟨hl,hr⟩ := bracket hv h D hu ht
  exact ⟨hl,hr,rational_sound hv h D hp.mass hu ht⟩

/-- Copy only the entries used by the last successful test. -/
def packet (o : Oracle) (b : Box) (f g : ℚ) : Packet :=
  ⟨b, o.time b.k, fun m => o.coeff b.k m, f, g⟩

lemma packet_accurate (H : AccurateAt o a T b) {f g : ℚ}
    (m : FractionsAt M b.k f g) : (packet o b f g).AccurateFor M a T :=
  ⟨H.time,fun j i => H.coeff j j.isLt i,m⟩

lemma packet_value (o : Oracle) (b : Box) (f g z : ℚ) :
    value (packet o b f g).data b z = value o b z := by
  funext i
  apply Finset.sum_congr rfl
  intro m hm
  simp [packet,Packet.data, Finset.mem_range.mp hm]

theorem packet_validate (o : Oracle) (b : Box) (f g ε : ℚ) :
    (packet o b f g).validate ε = check o ε b := by
  change check _ _ b = _
  rw [Bool.eq_iff_iff,check_iff,check_iff]
  simp only [high,midVector,margin,residual,packet_value]
  rfl

theorem packet_output (o : Oracle) (b : Box) (f g : ℚ) :
    (packet o b f g).output = positions o b f g := by
  change positions (packet o b f g).data b f g = _
  simp only [positions,midVector,packet_value]

end Search

end ThreeBody.Space
