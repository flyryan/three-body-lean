import SpinChartPlanet

/-! The normalized energy and both forces are integral in the square-root chart. -/
namespace Three.Charted
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV LogPole
variable {K L : Type*} [Field K] [Field L] {ι : K →+* L}
  {a b d t x y : L} {u e v : K} {S : Subring L} {p : UV K} {P : Body K}
variable {F : Type*} [Field F] {g : UV L →+* F} {D : UV K → UV K} {δ : F → F}
variable {B : Subring K} {w : K} {s z : L}
variable {R T : Subring K} {v₀ : Fin 4 → K}
variable {G : UV K →+* F} {q c₀ : K} {ρ : Fin 3 → K}


lemma Geometry.collision (m : Geometry P B R) (M : P.Constants B) {i : Fin 3}
    (a : Branch.Parameter (cover R P.ρ) (P.ρ i))
    (k : ∀ x, LogPole.Clears (cover R P.ρ) (P.ρ i) x)
    (u : AtRoot R P.ρ i) (e : t*t=ι (P.ρ i)) :
    Weights P B ι (Branch.further a.mem e) 1 t (t^6) (t^4) (t^6) := by
  have p := a.lift k e
  have l := m.position (ι:=ι) (S:=Branch.further a.mem e)
    (fun _ j => Branch.lift_old a.mem e (Branch.base _ _ j))
  refine l.weights M p.ne p.mem (Subring.pow_mem _ p.mem 4) (by ring) (by ring)
    ?_ (Subring.one_mem _) (by ring)
  intro j
  rw [invR,one_mul]
  by_cases h : j=i
  · subst j
    rw [pow_two,e,div_self ((map_ne_zero_iff _ ι.injective).mpr a.ne)]
    exact Subring.one_mem _
  · have w := Branch.lift_old a.mem e (u.inv_root j h)
    rw [map_inv₀] at w
    rw [div_eq_mul_inv]
    exact Subring.mul_mem _ (Subring.pow_mem _ p.mem _) w

end
end Three.Charted
