import DilationRead

/-! Physical time and velocity freedom supply the two derivations on a fixed joint level. -/
namespace Three.Dilation
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre


theorem actual [LinearOrder E] [IsStrictOrderedRing E] (w : Ruler.At m h ℓ S φ)
    (v : m.Persists S) (n : ∃ r∈S, area r≠0) (a : ¬algebraicRates S)
    (p : ∀ i, 0<φ (rootVar i)) :
    ∃ F Z, Motion m (φ.comp sc) (φ ∘ position) (φ ∘ velocity)
      (φ ∘ (m.derivative ∘ velocity)) F Z := by
  obtain ⟨Z,z,l,j⟩ := Jacobi.vertical w.valid w.kernel a
  obtain ⟨F,f,y⟩ := w.flow v
  have t := (Fibre.fixes_iff z).mp l
  have d : Delta (φ.comp sc) Z := ⟨z,t.1⟩
  refine ⟨F,Z,⟨_,_,read_newton w n p,matrix_force m φ⟩,
    ⟨f,fun r => (y (sc r)).trans (by rw [m.dsc,map_zero])⟩,?_,?_,?_,d,
    funext t.2,fun u => j (fun i => congrFun u i),
    Sphere.orthogonal d (Oval.heldWeight w z l)⟩
  · funext i
    change F (φ (position i))=φ (velocity i)
    rw [y,position,m.Dq]
    rfl
  · exact funext fun _ => y _
  intro D k
  have e : Sphere.spin m (φ.comp sc) (φ ∘ position) (φ ∘ velocity)=
      (φ.comp sc) ∘ (m.mass • ℓ) := w.value
  rw [e]
  exact funext fun _ => k.fixed _

lemma lift_symmetry (w : Ruler.At m h ℓ S φ) (u : m.Persists S)
    (e : Rigidity.symmetry m (φ ∘ rootVar)) :
    m.isosceles S := by
  obtain ⟨i,j,n,t,k⟩ := e
  have z : rootVar i-rootVar j∈equationsOf S := by
    rw [←w.kernel,RingHom.mem_ker,map_sub,sub_eq_zero]
    exact k
  have x (r) (y : r∈S) : dist r.1.pair i=dist r.1.pair j := by
    have b := z _ (Set.mem_image_of_mem relative y)
    rwa [map_sub,Jacobi.root_value (w.valid r y),Jacobi.root_value (w.valid r y),
      sub_eq_zero] at b
  exact ⟨i,j,n,t,fun r y => ⟨x r y,Data.equal_rates w.level u x r y⟩⟩

end
end Three.Dilation
