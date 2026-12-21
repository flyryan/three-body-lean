module

public import LineBox.Stage

@[expose] public section
noncomputable section
namespace LineBox
open LineGuard LineSeries LinePath Four Set Filter Topology
open scoped Matrix Classical

namespace Packet
variable {v : Packet} {t : Table Ball}
abbrev Samples (v : Packet) (t : Table Ball) (h : Bool) :=
  v.sample t h 1=true ∧ v.sample t h 2=true ∧ v.sample t h 3=true ∧
    v.sample t h 4=true ∧ v.sample t h 5=true

lemma high {h : Bool} (e : v.stage t h=true) (g : v.Samples t h) :
    away (eliminate count (v.f t h) (v.g t h))=true :=
  let a:=(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp e).1).1
  final (v:=v) a g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2

lemma half (e : v.stage t true=true) (g : v.Samples t true) : halfReject t=true := by
  have u:=high e g
  simp only [stage,base,Bool.and_eq_true,ite_true] at e
  have p : pivot t=v.p := same_eq e.1.2
  have a : LinePath.pitch t = v.pitch t true := by unfold LinePath.pitch;rw [p];rfl
  have s : sweep t 7 1 (LinePath.pitch t)=v.s := by rw [a];exact same_eq e.2
  have b : width t 7 1 (LinePath.pitch t)=v.speed t true := by
    unfold width
    rw [s,a]
    rfl
  have y : residualTilt count t=eliminate count (v.f t true) (v.g t true) := by
    dsimp only [residualTilt]
    rw [b,a]
    rfl
  simp only [halfReject,Bool.and_eq_true]
  rw [y,p,s]
  exact ⟨⟨e.1.1.1.1,e.1.1.1.2⟩,u⟩

lemma flat (e : v.stage t false=true) (g : v.Samples t false) : zeroReject t=true := by
  have u:=high e g
  simp only [stage,base,Bool.and_eq_true,Bool.false_eq_true,ite_false] at e
  have s : sweep t 8 2 (fun _=>0)=v.s := same_eq e.2
  have b : width t 8 2 (fun _=>0)=v.speed t false := by
    unfold width
    rw [s]
    rfl
  have y : residualFlat count t=eliminate count (v.f t false) (v.g t false) := by
    dsimp only [residualFlat]
    rw [b]
    rfl
  simp only [zeroReject,Bool.and_eq_true]
  rw [y,s]
  exact ⟨e.1.1.1.2,u⟩

variable (d : Data)
def atH (i : Fin 2) := window (d.tilt i) (2^70)
def atZ (i : Fin 3) := window (d.flat i) (2^77)
def tableH (i : Fin 2) := compact d.scheme.μ d.scheme.X d.scheme.l (1/count 2) (atH d i) 0
def tableZ (i : Fin 3) := compact d.scheme.μ d.scheme.X d.scheme.l 0 (atZ d i)
  (d.scheme.pitch0 (atZ d i))

def prelimH (i : Fin 2) :=
  testAt d.scheme.P (fun t=>away (d.scheme.J t)) (d.tilt i) (2^70)
def prelimZ (i : Fin 3) :=
  testAt d.scheme.G (fun t=>away (d.scheme.P t)) (d.flat i) (2^77)

lemma acceptH (i : Fin 2) (c : prelimH d i=true)
    (e : v.stage (tableH d i) true=true) (g : v.Samples (tableH d i) true) :
    d.testH i=true := by
  obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp c
  exact Bool.and_eq_true_iff.mpr ⟨a,Bool.and_eq_true_iff.mpr ⟨b,half e g⟩⟩

lemma acceptZ (i : Fin 3) (c : prelimZ d i=true)
    (e : v.stage (tableZ d i) false=true) (g : v.Samples (tableZ d i) false) :
    d.testZ i=true := by
  obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp c
  exact Bool.and_eq_true_iff.mpr ⟨a,Bool.and_eq_true_iff.mpr ⟨b,flat e g⟩⟩
end Packet

end LineBox
