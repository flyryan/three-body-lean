import IsoOrderSecond

/-! Obstruction for a pole with arbitrary residue field of characteristic zero. -/
namespace Three.IsoOrder
noncomputable section
open Symmetry
variable {R K : Type*} [CommRing R] [Field K] {D : R → R} {φ : R →+* K}
  {n m : ℕ} {x y : R} {a b : K}


theorem impossible [IsDomain R] [CharZero K] {w c z t y l κ : R}
    (d : Law D) (p : φ w=0) (q : φ (D w)=1) (nz : w≠0)
    (s : D t=0) (f : D z=w*(y-c*z)) (r : w*l=y-(1+c)*z)
    (j : φ (1+4*c)=0 → 1+4*c=0)
    (a : φ (1-t^2)≠0) (b : φ (1+κ)≠0) (k : φ (10+κ)≠0)
    (e : balance D w c κ (w^2+t^2+z^2)) : False := by
  have u:=residual nz p q j k e
  exact mismatch d p q b (start d p q s f r u) a e


open IsoPole

variable {E : Type*} [Field E] [CharZero E] {F : E → E} {w c v z t y l κ : E}

omit [CharZero E] in
lemma restrict {R : Subring E} (u : LogPole.Stable R F) (W C K X : R)
    (e : balance F W C K X) : balance (LogPole.cut u) W C K X := by
  unfold balance at e ⊢
  apply Subtype.ext
  exact e

theorem no_branch (d : Law F) (k : F c=0) (r : F t=0) (h : F κ=0)
    (w₁ : F w=1-c*w^2) (w₂ : F w≠0) (v₁ : F v=c-v^2) (inv : w*v=1)
    (y₁ : F y=l) (x₁ : F l= -y) (z₁ : F z=w*(y-c*z)) (zero : w*l=y-(1+c)*z)
    (a : 1-t^2≠0) (b : 1+κ≠0) (j : 10+κ≠0)
    (e : balance F w c κ (w^2+t^2+z^2)) : False := by
  obtain ⟨S,L,Y,Z⟩:=location_of d k w₁ w₂ v₁ inv y₁ x₁ z₁
  have :=S.maximal
  let B:=S.R ⧸ S.Q
  let : Field B:=Ideal.Quotient.field S.Q
  let ψ : S.R →+* B:=Ideal.Quotient.mk S.Q
  have : CharZero B:=S.characteristic d ψ
  let D:=LogPole.cut S.steady
  let a₀:=S.into d
  let T : LineFlex.constants d := ⟨_,r⟩
  let C : LineFlex.constants d := ⟨_,k⟩
  let K : LineFlex.constants d := ⟨_,h⟩
  let W : S.R:=⟨_,S.coordinate⟩
  let A : S.R:=⟨_,L⟩
  let Y' : S.R:=⟨_,Y⟩
  let Z' : S.R:=⟨_,Z⟩
  have p : ψ W=0:=Ideal.Quotient.eq_zero_iff_mem.mpr S.zero
  have w₃ : D W=1-a₀ C*W^2 := by
    apply Subtype.ext
    exact w₁
  have q : ψ (D W)=1:=by rw [w₃,map_sub,map_one,map_mul,map_pow,p];ring
  have j₁ : W≠0:=fun v=> left_ne_zero_of_mul_eq_one inv (congrArg Subtype.val v)
  have s : D (a₀ T)=0:=Subtype.ext r
  have f : D Z'=W*(Y'-a₀ C*Z'):=Subtype.ext z₁
  have u : W*A=Y'-(1+a₀ C)*Z' :=Subtype.ext zero
  have g : Function.Injective (ψ.comp a₀):=(ψ.comp a₀).injective
  have i : ψ (1+4*a₀ C)=0 → 1+4*a₀ C=0:=by
    rw [←map_ofNat a₀ 4,←map_one a₀,←map_mul,←map_add]
    intro t
    exact (map_eq_zero_iff _ a₀.injective).mpr ((map_eq_zero_iff _ g).mp t)
  refine impossible (κ:=a₀ K) (LogPole.cut_law d S.steady) p q j₁ s f u i ?_ ?_ ?_ ?_
  · rw [←map_one a₀,←map_pow,←map_sub]
    exact (map_ne_zero_iff _ g).mpr (fun u=>a (congrArg Subtype.val u))
  · rw [←map_one a₀,←map_add]
    exact (map_ne_zero_iff _ g).mpr (fun u=>b (congrArg Subtype.val u))
  · rw [←map_ofNat a₀ 10,←map_add]
    exact (map_ne_zero_iff _ g).mpr (fun u=>j (congrArg Subtype.val u))
  apply restrict S.steady W (a₀ C) (a₀ K) (W^2+(a₀ T)^2+Z'^2)
  exact e

end
end Three.IsoOrder
