import SphereReplace

/-! A velocity replacement with the same quadratic norm and angular vector keeps the joint level. -/
namespace Three.Sphere
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {E : Type} [Field E] {φ : Phase →+* E} {Z D F : E → E}
  {g : ℝ →+* E} {Q U V₁ W A : Idx → E} {a b : E}


lemma kinetic (φ : Phase →+* E) (m : Data) :
    φ (sc (2*m.mass))*φ m.T=weight m (φ.comp sc) (φ ∘ velocity) (φ ∘ velocity) := by
  rw [←map_mul,massK,mapWeight]

lemma angular (φ : Phase →+* E) (m : Data) :
    φ (sc m.mass) • (φ ∘ m.L)=spin m (φ.comp sc) (φ ∘ position) (φ ∘ velocity) := by
  rw [←smap,massL]
  exact spinMap m sc φ position velocity

def Same (m : Data) (φ : Phase →+* E) (u : Idx → E) :=
  weight m (φ.comp sc) u u=weight m (φ.comp sc) (φ ∘ velocity) (φ ∘ velocity) ∧
  spin m (φ.comp sc) (φ ∘ position) u=
    spin m (φ.comp sc) (φ ∘ position) (φ ∘ velocity)

lemma Same.T (a : Same m φ U) : insert φ U m.T=φ m.T := by
  apply mul_left_cancel₀ (show φ (sc (2*m.mass))≠0 from
    (map_ne_zero (φ.comp sc)).mpr (mul_pos two_pos m.mass_pos).ne')
  have i := kinetic (insert φ U) m
  rw [inserted,Sphere.fixed,a.1,←kinetic] at i
  have k : insert φ U (sc (2*m.mass))=φ (sc (2*m.mass)) := base _ _ _
  rwa [k] at i

lemma Same.L (a : Same m φ U) : insert φ U ∘ m.L=φ ∘ m.L := by
  apply smul_right_injective (V E)
    (show φ (sc m.mass)≠0 from (map_ne_zero (φ.comp sc)).mpr m.mass_pos.ne')
  have i := angular (insert φ U) m
  rw [inserted,Sphere.fixed,pos,a.2,←angular] at i
  have k : insert φ U (sc m.mass)=φ (sc m.mass) := base _ _ _
  rwa [k] at i

lemma Same.transfer (a : Same m φ U) (s : m.joint h ℓ≤RingHom.ker φ) :
    m.joint h ℓ≤RingHom.ker (insert φ U) := by
  obtain ⟨u,v⟩ := joint_le.mp s
  refine joint_le.mpr ⟨?_,fun j => ?_⟩
  · rw [RingHom.mem_ker,map_sub,Data.H,map_sub,a.T,
      show insert φ U m.U=φ m.U from base _ _ _,
      show insert φ U (sc h)=φ (sc h) from base _ _ _]
    rwa [RingHom.mem_ker,map_sub,Data.H,map_sub] at u
  rw [RingHom.mem_ker,map_sub,show insert φ U (m.L j)=_ from congrFun a.L j,
    show insert φ U (sc (ℓ j))=φ (sc (ℓ j)) from base _ _ _]
  have e := v j
  rwa [RingHom.mem_ker,map_sub] at e

end
end Three.Sphere
