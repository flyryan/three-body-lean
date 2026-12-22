import LogPoleUnit

/-! Coefficient test in a quadratic chart with the denominator on the branch itself. -/
namespace Three.LogPole
noncomputable section
open ZPlane ZPlane.Body
variable {E : Type*} [Field E] {D : E → E} {S T : Subring E}
  {u v x y f a b c z t : E}
open SquareClasses


theorem at_branch [IsNoetherianRing S] {L : Type*} [CommRing L] [IsDomain L]
    {D : L → L} {p f : UV E} {k : UV E →+* L}
    (a : t*t∈S) (r : Reduced S (t*t)) (b : Separate S t) (n : t≠0)
    (j : Function.Injective k) (d : Law D)
    (w : Stable ((charts (root S t a)).map k) D)
    (h : Multiple ((charts (root S t a)).map k) (k (UV.c t)) (D (k (UV.c t))))
    (v : Clears (charts (root S t a)) (UV.c t) p)
    (c : Clears (charts (root S t a)) (UV.c t) f)
    (g : k p≠0) (e : D (k p)=k f*k p) :
    ∀ i, f.coeff i∈root S t a := by
  let _ := root_noetherian a
  exact coefficient (ambient j d (adjoined a) n (ramify a r b) w h v c g e)

end
end Three.LogPole
