import PhaseActualPinned

/-! Transport the Newtonian pair forces and squared lengths without assuming zero angular momentum. -/
namespace Three.PhaseActual
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Axial IsoSample 
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {t : Edge} {F W : E → E} {r : Snapshot}

structure Flow (m : Data) (φ : Phase →+* E) (F : E → E) : Prop where
  law : Law F
  flow : ∀ p,F (φ p)=φ (m.derivative p)

lemma Flow.real (o : Flow m φ F) (a) : F (scalar φ a)=0 := by
  rw [scalar,RingHom.comp_apply,o.flow,m.dsc,map_zero]

lemma Flow.step (o : Flow m φ F) (t) (j) :
    F ∘ IsoSample.pos φ t j=rate φ t j := by
  have v : F ∘ (φ ∘ position)=φ ∘ velocity:=by
    funext i
    change F (φ (position i))=φ (velocity i)
    rw [o.flow]
    exact congrArg φ (m.Dq i)
  rw [IsoSample.pos,Axial.diff o.law,v,rate]

variable (w : Ruler.At m h ℓ S φ)
include w

lemma nonzero (n : ∃ r∈S,area r≠0) (t) (j) :
    IsoSample.pos φ t j ⋆₃ IsoSample.pos φ t j≠0 := by
  obtain ⟨r,i,n⟩:=n
  intro b
  rw [IsoSample.pos,←Axial.hom,←map_dot,w.vanishes] at b
  have k:=b _ (Set.mem_image_of_mem relative i)
  rw [map_dot,Axial.hom,read_q (w.valid r i)] at k
  exact (norm_positive (Axial.both n t j)).ne' k

variable (a : Match m t S)
include a

lemma other_side : φ (rootVar (Axial.right t))=side φ t := by
  rw [side,←sub_eq_zero,←map_sub,w.vanishes]
  rintro _ ⟨r,k,rfl⟩
  rw [map_sub,Jacobi.root_value (w.valid r k),Jacobi.root_value (w.valid r k),a.dist r k,sub_self]

lemma height_square : IsoSample.pos φ t true ⋆₃ IsoSample.pos φ t true = IsoPair.width (base φ t) (side φ t) := by
  have s:=parallelogram (φ ∘ position) t
  rw [←Place.base2,←Place.base2,←Place.base2,other_side w a] at s
  change Axial.H t (φ ∘ position) ⋆₃ Axial.H t (φ ∘ position) = 4*side φ t^2-base φ t^2
  unfold base side at *
  linear_combination s

lemma acceleration (o : Flow m φ F) (j) :
    F ∘ rate φ t j=φ (factor m t j) • IsoSample.pos φ t j := by
  have v : F ∘ (φ ∘ velocity)=φ ∘ (m.derivative ∘ velocity):=funext fun i=>o.flow _
  rw [rate,Axial.diff o.law,v,IsoSample.pos,←Axial.hom,←Axial.hom φ t j position]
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
end Three.PhaseActual
