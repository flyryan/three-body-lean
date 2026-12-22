import IsoSampleScalar

/-! Newton acceleration equations and the parallel axes, transferred to a field point. -/
namespace Three.IsoSample
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Axial
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h : ℝ} {S : Set Snapshot}
  {t : Edge} {F W : E → E} {r : Snapshot}


lemma step (o : Fibre.Orbit m h φ F) (t) (j) :
    F ∘ pos φ t j=rate φ t j := by
  have v : F ∘ (φ ∘ position)=φ ∘ velocity:=funext o.position
  rw [pos,Axial.diff o.law,v,rate]

variable (w : Ruler.At m h 0 S φ)
include w

lemma norm (n : ∃ r∈S,area r≠0) (t) (j) :
    pos φ t j ⋆₃ pos φ t j≠0 := by
  obtain ⟨r,i,n⟩:=n
  intro b
  rw [pos,←Axial.hom,←map_dot,w.vanishes] at b
  have k:=b _ (Set.mem_image_of_mem relative i)
  rw [map_dot,Axial.hom,read_q (w.valid r i)] at k
  exact (norm_positive (Axial.both n t j)).ne' k

variable (a : Match m t S)
include a

lemma parallel (j) : pos φ t j ×₃ rate φ t j=0 := by
  rw [pos,rate,←Axial.hom,←Axial.hom]
  apply w.cross
  intro r i
  rw [Axial.hom,Axial.hom,read_q (w.valid r i),read_v (w.valid r i)]
  exact a.axes w.level i j

lemma force (o : Fibre.Orbit m h φ F) (j) :
    F ∘ rate φ t j=φ (factor m t j) • pos φ t j := by
  have v : F ∘ (φ ∘ velocity)=φ ∘ (m.derivative ∘ velocity):=funext fun i=>o.flow _
  rw [rate,Axial.diff o.law,v,pos,←Axial.hom,←Axial.hom φ t j position]
  funext i
  simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul]
  rw [←map_mul,←sub_eq_zero,←map_sub,w.vanishes]
  rintro _ ⟨r,k,rfl⟩
  rw [map_sub,map_mul,actual (w.valid r k),sub_eq_zero]
  change (observe (relative r) ∘ axis t j (m.derivative ∘ velocity)) i =
    Axial.slope m t r.1 j * (observe (relative r) ∘ axis t j position) i
  rw [Axial.hom,Axial.hom,read_q (w.valid r k),read_a (w.valid r k)]
  exact congrFun (Axial.acceleration a.mass (a.dist r k) j) i

end
end Three.IsoSample
