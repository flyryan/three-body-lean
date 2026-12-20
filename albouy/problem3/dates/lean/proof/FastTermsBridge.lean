import FastTermsReduce
import FastTermsVelocity

/-! Moving the derivative and cross difference between the physical set and the cleared chart. -/
namespace Three.FastTerms
noncomputable section
open Filter Topology Set PoleClock FastTurn PoleChart RealPhase RealPhase.Data FastSlide FastFlow FastRow
variable {m : Data} {S : Set Snapshot} {c d : ℝ} {J : Set ℝ} {M N : Span}
variable {F G P Q : Signal} {v u : ℝ → ℝ} {g : Phase}


def Identity (S : Set Snapshot) (J : Set ℝ) (d : ℝ) (F G P Q : Signal) :=
  ∀ x ∈ relative '' S, ∀ t ∈ J, P x t * G x t - F x t * Q x t = d * (G x t)^2

variable {B : Window m S} {n : ℕ} {f g : Space → ℝ → ℝ}

theorem movement (a : SumOf m c J M F P) (b : SumOf m c J M G Q)
    (r : Agrees B n f F) (s : Agrees B n g G) (i : Identity S J d F G P Q) :
    ∀ x ∈ B.A.O, Physical B.A c d J f g x := by
  intro x j
  filter_upwards [a.velocity B x j,b.velocity B x j,B.good x j] with w p q k hp t y
  have l := k hp
  have z : Rate (fun h => F (B.read (step B.A c w h)) (t+h))
      (fun h => G (B.read (step B.A c w h)) (t+h)) d 0 :=
    ⟨_,_,p hp t y,q hp t y,by
      simp only [FastSlide.start,add_zero]; exact i _ (B.member w l) t y⟩
  have o : ∀ᶠ h in 𝓝 0, B.legal (step B.A c w h) := by
    have v : Tendsto (step B.A c w) (𝓝 0) (𝓝 w) := by
      simpa only [FastSlide.start] using (step_zero B.A c w).continuousAt.tendsto
    exact v.eventually (B.nearby w l)
  refine adjust (clear z (FastSlide.power (first_move B.A c w) n)) ?_ ?_
  · exact o.mono fun h t' => (r _ t' _).symm
  · exact o.mono fun h t' => (s _ t' _).symm

theorem crossed (B : Window m S) (w : ∀ z ∈ S, m.Valid z)
    (a : SumOf m c J M F P) (b : SumOf m c J M G Q)
    {n : ℕ} {f g : Space → ℝ → ℝ}
    (h : Row B.A.O M f) (k : Row B.A.O M g)
    (r : Agrees B n f F) (s : Agrees B n g G)
    (t u : ℝ) :
    ∃ q : Phase, (∀ x ∈ relative '' S, F x t * G x u - G x t * F x u = observe x q) ∧
      Ready B.A.O (fun z => wedge f g u z t) ∧
      ∀ z, B.legal z → wedge f g u z t = z.1^(n+n) * observe (B.read z) q := by
  obtain ⟨A,i⟩ := a.slice w t
  obtain ⟨B',j⟩ := b.slice w u
  obtain ⟨C,l⟩ := b.slice w t
  obtain ⟨D,v⟩ := a.slice w u
  have m' (x) (o : x ∈ relative '' S) :
      F x t * G x u - G x t * F x u = observe x (A*B'-C*D) := by
    rw [map_sub,map_mul,map_mul,i x o,j x o,l x o,v x o]
  refine ⟨_,m',((h.slice t).mul (k.slice u)).sub ((k.slice t).mul (h.slice u)),?_⟩
  intro z o
  simp only [wedge,r z o,s z o,← m' _ (B.member z o),pow_add]
  ring

end
end Three.FastTerms
