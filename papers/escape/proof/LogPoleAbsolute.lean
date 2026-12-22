import LogPoleMap

/-! Logarithmic regularity after a chosen polynomial embedding in a larger field. -/
namespace Three.LogPole
noncomputable section
open ZPlane ZPlane.Body
variable {A L : Type*} [CommRing A] [CommRing L] {S : Subring A}
  {u x y f b : A} {i : A →+* L}


theorem absolute [IsDomain L] [IsNoetherianRing S] {D : L → L}
    (j : Function.Injective i) (d : Law D) (a : u∈S) (n : u≠0)
    (r : Reduced S u) (w : Stable (S.map i) D)
    (h : Multiple (S.map i) (i u) (D (i u))) (v : Clears S u f) (c : Clears S u b)
    (g : i f≠0) (p : D (i f)=i b*i f) : b∈S := by
  let _ := noetherian i S
  exact reflect j (regular d w (across i a) ((map_ne_zero_iff i j).mpr n)
    (reduced_map j r) h (map_clear i v) p g (map_clear i c))

theorem ambient {E : Type*} [Field E] [IsDomain L] {D : L → L}
    {T : Subring E} [IsNoetherianRing T] {z : E} {p f : UV E} {k : UV E →+* L}
    (j : Function.Injective k) (d : Law D) (a : z∈T) (n : z≠0)
    (r : Reduced T z) (w : Stable ((charts T).map k) D)
    (h : Multiple ((charts T).map k) (k (UV.c z)) (D (k (UV.c z))))
    (v : Clears (charts T) (UV.c z) p) (c : Clears (charts T) (UV.c z) f)
    (g : k p≠0) (e : D (k p)=k f*k p) : f∈charts T := by
  let _ := charts_noetherian T
  exact absolute j d (chart_C a) (MvPolynomial.C_ne_zero.mpr n)
    (chart_reduced a n r) w h v c g e

end
end Three.LogPole
