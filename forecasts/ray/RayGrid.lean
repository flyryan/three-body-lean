module

public import RayPhase
public import Drive.Flight

/-! The boundaries vary with the same slope for all rows. No time
change is made to Newton's equations. -/
@[expose] public noncomputable section
namespace Drive.Ray
open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Burrau
open ThreeBody.Space.Tidal.Scattering ThreeBody.Release Ephem
open Seven (masses)

variable {f : ℝ → Triple3} {ν t u ε d : ℝ} {i : ℕ}

structure Model (f : ℝ → Triple3) (ν : ℝ) : Prop where
  launch : Sample (f 72) (deriv f 72)
  arc : ∀ t ≥ 72, outgoing.Arc f 72 t
  rate : |ν-7.305105| ≤ 0.000174
  tail : ∀ t ≥ 72, |Scattering.clock masses f t-ν| ≤
    clockFee masses 4.1 4.416/outgoing.gap (f t)^3

def nominal (ν t : ℝ) := 72 + ν*(t-72)/7.305105
def fence (ν : ℝ) (i : ℕ) := 72 + 7.305105*(boundary i-72)/ν

lemma scaled (ν t : ℝ) : 7.305105*(nominal ν t-72) = ν*(t-72) := by
  unfold nominal
  ring

lemma Model.pos (m : Model f ν) : 0 < ν := by linarith only [(abs_le.mp m.rate).1]

lemma Model.inverse (m : Model f ν) (i : ℕ) : nominal ν (fence ν i) = boundary i := by
  have h := m.pos
  unfold nominal fence
  field_simp
  ring

lemma Model.mono (m : Model f ν) : StrictMono (nominal ν) :=
  fun _ _ h => by
    have := m.pos
    unfold nominal
    gcongr

lemma Model.ordered (m : Model f ν) : StrictMono (fence ν) := by
  intro i j h
  rw [← m.mono.lt_iff_lt,m.inverse,m.inverse]
  exact increasing h

@[simp] lemma first (ν : ℝ) : fence ν 0 = 72 := by simp [fence]

lemma Model.cell (m : Model f ν) (h : t ∈ Icc (fence ν i) (fence ν (i+1))) :
    72 ≤ t ∧ |delay (target i) (nominal ν t)| ≤ 1.8 := by
  refine ⟨(first ν).symm.le.trans ((m.ordered.monotone (Nat.zero_le i)).trans h.1),short ?_⟩
  simpa only [m.inverse,Set.mem_Icc] using
    And.intro (m.mono.monotone h.1) (m.mono.monotone h.2)

lemma Model.cover (m : Model f ν) (ht : 72 ≤ t) :
    ∃ i, t ∈ Icc (fence ν i) (fence ν (i+1)) := by
  obtain ⟨i,hi⟩ := exists_nat_gt (nominal ν t * 10)
  have b : nominal ν t ≤ boundary (i+1) := by
    rw [boundary,ite_eq_right (Nat.succ_ne_zero _)]
    unfold forecast target
    push_cast
    linarith only [hi,pi_gt_d20,mul_le_mul_of_nonneg_left pi_gt_d20.le (Nat.cast_nonneg i)]
  have a := m.mono.monotone ht
  rw [show nominal ν 72 = 72 by simp [nominal]] at a
  rcases Drive.split (i:=i+1) ⟨a,b⟩ with h|⟨j,_,l,r⟩
  · have e := m.mono.injective (h.trans (show 72 = nominal ν 72 by simp [nominal]))
    exact ⟨0,by rw [e,← first ν]; exact left_mem_Icc.mpr (m.ordered.monotone (by decide))⟩
  exact ⟨j,m.mono.le_iff_le.mp (by rw [m.inverse]; exact l),
    m.mono.le_iff_le.mp (by rw [m.inverse]; exact r)⟩

lemma Model.rates (m : Model f ν) (ht : 72 ≤ t) :
    Rates masses f 72 t 4.1 16.289425 16.289941 7.305105 0.000174 := by
  have g := m.launch.settings
  exact calibrated (m.arc t ht) g.price g.low g.high g.peak g.bound g.forward g.slow g.fast

lemma Model.inputs (m : Model f ν) : Inputs (S f 72) (C f 72) :=
  ⟨m.launch.inputs.1,m.launch.inputs.2⟩

lemma Model.compare (m : Model f ν) (ht : 72 ≤ t) (g : Tag (S f 72) (C f 72) u ε) :
    ∃ d, At (delay u (nominal ν t)) ε (S f t) (C f t) d ∧
      |d-S f t-delay u (nominal ν t)| ≤ 0.010 := by
  have a := m.arc t ht
  have r := m.rates ht
  obtain ⟨θ,w⟩ := lift a
  have s := (trackS a w r.root).trans m.launch.paid.2
  have c := (trackC a w r.root).trans m.launch.paid.2
  have k : outgoing.tail (phaseFee outgoing 4.1 4.416) (f 72) ≤ 0.007 := by
    have p : 0 ≤ phaseFee outgoing 4.1 4.416 := by
      have x := feeS_pos outgoing (A:=4.1) (by norm_num)
      have y := feeC_pos outgoing
      unfold phaseFee clockFee
      rw [gm_first]
      positivity
    apply (m.launch.tail p).trans
    rw [phaseFee,clockFee,feeS,feeC,constants.1,gm_first]
    norm_num [outgoing,masses]
  have h := (uniform_mean a w r m.launch.cost.reserve m.tail).trans k
  change |mean (S f 72) (C f 72) (θ t)-ν*(t-72)| ≤ 0.007 at h
  refine ⟨θ t-u,meet m.inputs g (by rw [scaled]; exact h.trans (by norm_num)) s c,?_⟩
  change |S f t-sine (S f 72) (C f 72) (θ t)| ≤ 0.0017 at s
  rw [delay,scaled,abs_le]
  rw [mean] at h
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,(abs_le.mp s).1,
    (abs_le.mp s).2,m.inputs.initialS.1,m.inputs.initialS.2]

end Drive.Ray
