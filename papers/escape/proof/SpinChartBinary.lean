import SpinChartCoefficient

/-! The derivative preserves the scaled velocity chart at a binary divisor. -/
namespace Three.Charted
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV LogPole
variable {K L : Type*} [Field K] [Field L] {ι : K →+* L}
  {a b d t x y : L} {u e v : K} {S : Subring L} {p : UV K} {P : Body K}
variable {F : Type*} [Field F] {g : UV L →+* F} {D : UV K → UV K} {δ : F → F}
variable {B : Subring K} {w : K} {s z : L}
variable {R T : Subring K} {v₀ : Fin 4 → K}
variable {G : UV K →+* F} {q c₀ : K} {ρ : Fin 3 → K}


theorem binary [CharZero F] {i : Fin 3} (h : Lift ι t (t^6) g D δ)
    (f : Newton P B w D) (source : Source B P.cols R)
    (a : Branch.Parameter (cover R P.ρ) (P.ρ i))
    (v : ∀ x, LogPole.Clears (cover R P.ρ) (P.ρ i) x)
    (j : AtRoot R P.ρ i) (e : t*t=ι (P.ρ i))
    (r : Weights P B ι (Branch.further a.mem e) 1 t (t^6) (t^4) (t^6)) :
    Control (Branch.further a.mem e) t g δ := by
  have m := a.lift v e
  have k := finite h f r source (fun _ l => Branch.lift_old a.mem e (Branch.base _ _ l))
  have b := root_rate h.law (j.ne i) e m (k (j.sq i))
  have y := next_rate h.law e m b
  have z := rates_above j h.law m e (fun _ l => Branch.lift_old a.mem e l) k
  exact r.control h f y (further_rates h.law a.mem e z y) y

end
end Three.Charted
