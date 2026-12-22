import SpinChartCover

/-! Control when no distance vanishes at the prime. -/
namespace Three.Charted
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV LogPole
variable {K L : Type*} [Field K] [Field L] {ι : K →+* L}
  {a b d t x y : L} {u e v : K} {S : Subring L} {p : UV K} {P : Body K}
variable {F : Type*} [Field F] {g : UV L →+* F} {D : UV K → UV K} {δ : F → F}
variable {B : Subring K} {w : K} {s z : L}
variable {R T : Subring K} {v₀ : Fin 4 → K}
variable {G : UV K →+* F} {q c₀ : K} {ρ : Fin 3 → K}


theorem ordinary [CharZero F] (h : Lift (RingHom.id K) 1 q G D δ)
    (f : Newton P B w D) (r : Weights P B (RingHom.id K) (cover R P.ρ) 1 1 q q q)
    (source : Source B P.cols R)
    (a : Branch.Parameter (cover R P.ρ) q) (k : q∈R)
    (u : UnitsAt R P.ρ) : Control (cover R P.ρ) q G δ := by
  have e := finite h f r source (fun _ m => Branch.base _ _ m)
  exact r.control h f (fixed_scale _ _ h.law) (u.rates h.law a a.mem e) (e k).2

lemma unscaled [CharZero F] (h : Lift (RingHom.id K) 1 1 G D δ)
    (f : Newton P B w D) (r : Weights P B (RingHom.id K) (cover R ρ) q 1 1 1 c₀)
    (a : Branch.Parameter (cover R ρ) q) (u : UnitsAt R ρ)
    (e : R≤tested (RingHom.id K) G (cover R ρ) 1 h.law)
    (m : Multiple (target G (cover R ρ)) (pos G q) (δ (pos G q))) :
    Control (cover R ρ) q G δ :=
  r.control h f (fixed_scale _ _ h.law) (u.rates h.law a (Subring.one_mem _) e) m

end
end Three.Charted
