import PlaceStill

/-! A specialized altitude can be zero while its velocity line is retained. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E : Type} [Field E] {c : ℝ →+* E} {D F Z : E → E}
  {U V' X Y : V E} {r s a b : E}
  {k : Link c (RingHom.id ℝ)} {u v : ℝ} {W T : V ℝ}


lemma align [CharZero E] (w : Wing r s X) (d : Delta c F)
    (f : F r=0) (g : F ∘ X=X) (l : F ∘ U=0)
    (n : X≠0) (h : k.rel r u) (e : k.vec U W) (a : k.vec X T) (v : ℝ) :
    ∃ (K : Link c (RingHom.id ℝ)) (P : V E), K.rel r u ∧ K.vec U W ∧
      K.vec (normed X (r+s)) (v • T) ∧ K.vec P T ∧
      (∃ x : E, P=x • X) ∧ P≠0 ∧ stationary c r s X P := by
  obtain ⟨j,j₀,j₁⟩ := pivotExists n a
  obtain ⟨L,R,G⟩ := w.pivot d f g j j₀ (c v)
  let K := L.comp k
  have eqY : K.vec (normed X (r+s)) (v • T) := L.next k G (k.scale (k.const v) a)
  have eqW : K.vec U W := fun i => ⟨_,R _ (congrFun l i),e i⟩
  have s₀ : K.rel r u := ⟨_,R _ f,h⟩
  by_cases t : T=0
  · have p : v • T=T := by rw [t,smul_zero]
    refine ⟨K,normed X (r+s),s₀,eqW,eqY,?_,⟨(r+s)⁻¹,rfl⟩,nonzero n w.sum,stationary_unit w.sum⟩
    rw [p] at eqY
    exact eqY
  have l' : F ∘ normed X (X j)=0 :=
    Place.still d.law j₀ (a:=1) ((congrFun g j).trans (one_mul _).symm) (g.trans (one_smul _ _).symm)
  have y : K.vec (normed X (X j)) (normed T (T j)) :=
    L.next k (fun i => R _ (congrFun l' i)) (k.normed a (a j) (j₁ t))
  have z : K.vec (c (T j) • normed X (X j)) T := by
    have o := K.scale (K.const (T j)) y
    change K.vec _ (T j • normed T (T j)) at o
    rwa [unnorm T (j₁ t)] at o
  refine ⟨K,_,s₀,eqW,eqY,z,⟨c (T j)*(X j)⁻¹,by rw [normed,smul_smul]⟩,
    ?_,stationary_index _ _ j₀⟩
  exact fun u => t (funext fun b => K.vanish (z b) (congrFun u b))

end
end Three.Place
