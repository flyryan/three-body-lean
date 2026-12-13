module

public import ThreeBody.PowerCombination

/-! # Matching the measured terminal impulse W to its quadratic series -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Power

def comparison (P : Track) (s lam b t : ℝ) :=
  mixed lam b P.ε (second.clock s (P.u t)) (third.clock s (P.u t))
    (fourth.clock s (P.u t))

def comparisonRate (P : Track) (s lam b t : ℝ) :=
  mixed lam b P.ε (rate P s 2 t) (rate P s 3 t) (rate P s 4 t)

def drive (P : Track) (t : ℝ) := P.g t * P.a t ^ 2 * P.θ t

lemma Law.comparison_sample {P : Track} {s : ℝ} (H : Law P) (hs : 0 < s) (lam b : ℝ) :
    ∃ t ∈ Ioo 0 P.T, P.W P.T - comparison P s lam b P.T =
      (drive P t - comparisonRate P s lam b t) * P.T := by
  let y := fun z => P.W z - comparison P s lam b z
  have hc (n : ℕ) (K : Kernel n) : ContinuousOn (fun z => K.clock s (P.u z)) (Icc 0 P.T) :=
    (K.clock_cont hs).comp_continuousOn H.uc
  have hy : ContinuousOn y (Icc 0 P.T) :=
    H.Wc.sub (mixed_cont _ _ _ (hc _ second) (hc _ third) (hc _ fourth))
  have hd (t : ℝ) (ht : t ∈ Ioo 0 P.T) :
      HasDerivAt y (drive P t - comparisonRate P s lam b t) t :=
    (H.dW _ ht).sub (mixed_deriv _ _ _ (second.along hs H ht)
      (third.along hs H ht) (fourth.along hs H ht))
  obtain ⟨t,ht,he⟩ := H.sample H.finish hy (fun z hz => (hd z hz).differentiableAt)
  have h₀ : y 0 = 0 := by simp [y,comparison,mixed,H.zero,H.rest,Kernel.clock_zero]
  rw [(hd _ ht).deriv,h₀,sub_zero] at he
  exact ⟨t,ht,he⟩

namespace Family
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {d x : ι → ℝ}
variable {s lam Tmax b c : ℝ} (A : Family L p s lam Tmax d)
include A

lemma mixed_endpoint (b : ℝ) :
    Matches L (fun i => (p i).ε)
      (fun i => comparison (p i) s lam b (p i).T)
      (fun i => W₀ s lam * factor b (p i).ε) := by
  have hh := mixed_match lam b A.thin (A.clock_end_match second)
    (A.clock_end_match third) (A.clock_end_match fourth)
  exact hh.trans (Matches.of_eq (Eventually.of_forall fun _ => torque_mass A.strength _ _ _))

lemma g_match (hg : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Expansion (p i) lam b δ)
    (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T) :
    Matches L (fun i => (p i).ε) (fun i => (p i).g (x i))
      (fun i => mixed lam b (p i).ε 1 ((p i).a (x i)) ((p i).a (x i)^2)) := by
  unfold Matches
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [A.pos,hg (ε/2) (half_pos hε),hx] with i hi h ht
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (pow_pos hi 2)]
  refine lt_of_le_of_lt ((div_le_iff₀ (pow_pos hi 2)).mpr ?_) (half_lt_self hε)
  unfold mixed
  simp only [mul_one,← sub_sub]
  exact h _ ht

variable (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Tidal (p i) s lam δ)
    (hg : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Expansion (p i) lam b δ)
include hc hg

lemma drive_match (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T)
    (ha : Tendsto (fun i => (p i).a (x i)) L (𝓝 c)) :
    Matches L (fun i => (p i).ε) (fun i => drive (p i) (x i))
      (fun i => comparisonRate (p i) s lam b (x i)) := by
  have ht := (A.weighted_tilt hx).mul_left (A.g_limit hx)
  have ht' : Matches L (fun i => (p i).ε) (fun i => drive (p i) (x i))
      (fun i => (p i).g (x i) * (p i).a (x i)^2) := by
    simpa only [drive,mul_assoc] using ht
  have hg' := (A.g_match hg hx).mul_right (ha.pow 2)
  have hm := mixed_match lam b A.thin (A.rates_match hc hx ha 2)
    (A.rates_match hc hx ha 3) (A.rates_match hc hx ha 4)
  refine (ht'.trans hg').trans (Matches.trans ?_ hm.symm)
  exact Matches.of_eq (Eventually.of_forall fun _ => mixed_gap _ _ _ _)

lemma W_match :
    Matches L (fun i => (p i).ε) (fun i => (p i).W (p i).T)
      (fun i => W₀ s lam * factor b (p i).ε) := by
  have hh : ∀ᶠ i in L, ∃ t ∈ Ioo 0 (p i).T, (p i).W (p i).T -
      comparison (p i) s lam b (p i).T =
      (drive (p i) t - comparisonRate (p i) s lam b t) * (p i).T :=
    A.bounds.mono fun _ B => B.comparison_sample A.strength lam b
  obtain ⟨x,hx,he⟩ := select_points hh
  have hd : Matches L (fun i => (p i).ε) (fun i => drive (p i) (x i))
      (fun i => comparisonRate (p i) s lam b (x i)) := by
    unfold Matches
    apply A.by_gap hx
    intro l hl c _ ha
    exact (A.restrict hl).drive_match (fun δ hδ => (hc δ hδ).filter_mono hl)
      (fun δ hδ => (hg δ hδ).filter_mono hl) (hx.filter_mono hl) ha
  apply Matches.trans _ (A.mixed_endpoint b)
  have hr := hd.mul_right A.time_limit
  unfold Matches at hr ⊢
  apply hr.congr'
  filter_upwards [he] with i hi
  rw [hi,sub_mul]

end Family
end ThreeBody.Release.Power
