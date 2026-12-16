module

public import ThreeBody.SpaceRarityLift

/-! # The missing condition at a zero parameter -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Place
variable {S K : Type} [CommRing S] [CommRing K]

/-- First nonzero term in the stationary equation when the
numerator of the spread vanishes to second order. -/
def head (k a d : S) :=
  7388747156700*k*a^3 + 2908922250780*k*a^2*d + 212558382036*k*a*d^2
    + 4326098868*k*d^3 - 27621091789200*a^3 + 13616642304720*a^2*d
    - 1246949239536*a*d^2 - 74307109968*d^3

lemma map_head (φ : S →+* K) (k a d : S) :
    φ (head k a d)=head (φ k) (φ a) (φ d) := by
  simp only [head,map_add,map_sub,map_mul,map_pow,map_ofNat]

set_option maxHeartbeats 2400000 in
lemma split_zero (k t a n d : S) :
    ∃ u v : S, row8 k 1 t a n d = n*u+t*(head k a d+t*v) := by
  let u :=
    1010685173097600*k^2*t^5*a*n + 3368950576992000*k^2*t^4*a^2
      - 918804702816000*k^2*t^4*a*d + 16323639696000*k*t^6*n^2
      - 1072085314154400*k*t^5*a*n - 31957670007900*k*t^5*n^2 + 21302027838000*k*t^5*n*d
      - 3709648044648000*k*t^4*a^2 - 601840859337900*k*t^4*a*n
      + 696368178324000*k*t^4*a*d + 7388747156700*k*t^4*n^2 - 8349437891340*k*t^4*n*d
      - 21313482372000*k*t^4*d^2 - 1200661080664500*k*t^3*a^2 - 139131776857500*k*t^3*a*n
      + 674389971801000*k*t^3*a*d + 2908922250780*k*t^3*n*d + 5860382100300*k*t^3*d^2
      - 139131776857500*k*t^2*a^2 + 7505374622760*k*t^2*a*d + 212558382036*k*t^2*d^2
      - 79773941110500*t^6*n^2 + 247231395765900*t^5*a*n + 124488912611700*t^5*n^2
      + 69096922303500*t^5*n*d + 1488887495140500*t^4*a^2 + 262681209308700*t^4*a*n
      - 74380016529000*t^4*a*d - 34217338264200*t^4*n^2 - 98282303044380*t^4*n*d
      - 15903304735500*t^4*d^2 + 478911667279500*t^3*a^2 + 187208363160000*t^3*a*n
      - 340225592452200*t^3*a*d + 947268533250*t^3*n^2 + 20564436339720*t^3*n*d
      + 24203301349500*t^3*d^2 + 167419623735000*t^2*a^2 + 3112952148000*t^2*a*n
      - 55139705744760*t^2*a*d + 212160651300*t^2*n^2 - 1518085325250*t^2*n*d
      - 3040976929536*t^2*d^2 + 2616431604750*t*a^2 - 18340675257600*t*a*n
      - 1972223390250*t*a*d + 180967621770*t*n*d + 127372494600*t*d^2 + 212160651300*a^2
      + 180967621770*a*d - 2185989390*d^2
  let v :=
    1010685173097600*k^2*t*a^3 - 918804702816000*k^2*t*a^2*d
      + 153134117136000*k^2*t*a*d^2 - 1039438034762400*k*t*a^3
      + 801228245454000*k*t*a^2*d - 87760305360000*k*t*a*d^2 + 4085553654000*k*t*d^3
      - 165713037480900*k*a^3 + 187811495972100*k*a^2*d - 62997847321500*k*a*d^2
      + 266330298780*k*d^3 + 87683513544900*t*a^3 - 67232155126500*t*a^2*d
      - 23890055962500*t*a*d^2 + 652211878500*t*d^3 + 236110869785700*a^3
      - 190972730648700*a^2*d + 47061247041900*a*d^2 - 2133512215380*d^3
  refine ⟨u,v,?_⟩
  unfold u v row8 head
  ring

variable {s : Type} [CommRing s] [IsDomain s]

/-- Cancel t² before reduction. Otherwise t=0 would give a
spurious common zero in every residue characteristic. -/
lemma saturate {k t r : s} (ht : t≠0) (h : Meets .still k 1 t r 1) :
    ∃ u v : s,
      25*r^2*(head k (wide k 1 t r 1) (det k 1 t)+t*v)^2 =
        278784*(4*k-3)^3*t^2*wide k 1 t r 1*det k 1 t*u^2 := by
  obtain ⟨u,v,he⟩ := split_zero k t (wide k 1 t r 1) (thin k 1 t r 1) (det k 1 t)
  refine ⟨u,v,?_⟩
  have hn := h.1
  have hq := h.2
  simp only [norm,one_pow,mul_one] at hn
  simp only [aux,quiet,one_mul] at hq
  rw [hq] at he
  have h₂ := congrArg (fun w : s => w^2) (eq_neg_of_add_eq_zero_left he.symm)
  rw [neg_sq] at h₂
  apply mul_left_cancel₀ (pow_ne_zero 2 ht)
  linear_combination -25*r^2*h₂-u^2*hn

end Place

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
