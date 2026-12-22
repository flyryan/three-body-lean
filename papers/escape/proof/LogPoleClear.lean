import LogPoleRegular

/-! The cofactor bound even when the polynomial is initially given over the fraction ring. -/
namespace Three.LogPole
noncomputable section
open ZPlane ZPlane.Body
variable {A : Type*} [CommRing A] [IsDomain A] {D : A → A} {S T : Subring A}
  {u v x y f a b c z t : A}


omit [IsDomain A] in
lemma add_clear (a : u∈S) (p : Clears S u x) (h : y∈S) : Clears S u (x+y) := by
  obtain ⟨n,l⟩ := p
  exact ⟨n,by rw [mul_add];exact S.add_mem l (S.mul_mem (S.pow_mem a n) h)⟩

theorem regular [IsNoetherianRing S] (d : Law D) (w : Stable S D)
    (a : u∈S) (j : u≠0) (r : Reduced S u) (h : Multiple S u (D u))
    (k : Clears S u f) (e : D f=b*f) (n : f≠0) (p : Clears S u b) : b∈S := by
  obtain ⟨m,l⟩ := k
  obtain ⟨v,t,g⟩ := h
  have z : D (u^m*f)=(b+(m:A)*v)*(u^m*f) := by
    rw [prodD d,e]
    have y := powers d u m
    rw [g] at y
    apply mul_left_cancel₀ j
    linear_combination f*y
  have i := S.mul_mem (nat_mem S m) t
  have q := remove d w a j r ⟨v,t,g⟩ l z (mul_ne_zero (pow_ne_zero m j) n) (add_clear a p i)
  simpa only [add_sub_cancel_right] using S.sub_mem q i

end
end Three.LogPole
