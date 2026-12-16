module

public import ThreeBody.SpaceRarityRegion15
public import ThreeBody.SpaceRarityMobile

/-! # The endpoint signs and exclusion outside a smaller interval -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Hull
variable {T D : Hull} {k t : ℝ}

lemma before (ht : T.holds t) (hd : D.holds (k*t)) (hp : 0<t) (hk : k≤19/2) :
    right T D=false :=
  (track ht hd).not_above (by linarith only [mul_le_mul_of_nonneg_right hk hp.le])

lemma after (ht : T.holds t) (hd : D.holds (k*t)) (hp : 0<t) (hk : 19/2≤k) :
    left T D=false :=
  (track ht hd).not_below (by linarith only [mul_le_mul_of_nonneg_right hk hp.le])

lemma through (ht : T.holds t) (hd : D.holds (k*t)) (hp : 0<t) (hk : k≤21/2) :
    later T D=false :=
  (track' ht hd).not_above (by linarith only [mul_le_mul_of_nonneg_right hk hp.le])

lemma past (ht : T.holds t) (hd : D.holds (k*t)) (hp : 0<t) (hk : 21/2≤k) :
    earlier T D=false :=
  (track' ht hd).not_below (by linarith only [mul_le_mul_of_nonneg_right hk hp.le])

end Hull

namespace Arc

/-- Evaluation of the stationary and moving expressions on the curve. -/
def U (k t : ℝ) := (moving k t rock).val
def V (k t : ℝ) := (moving k t slide).val

variable {k t : ℝ}

lemma Zone.ends (h : Zone k t) (hk : k≤19/2)
    (he : t=1/256 ∨ t=29/2048 ∨ k*t=7/64) : 0<U k t := by
  obtain ⟨A,T,D,i,hi⟩ := h.screened (skip:=Hull.sides) (test:=Hull.plusU) cert_ends (by
    intro T D ht hd
    rw [Hull.sides,Hull.before ht hd h.pos hk,Bool.false_or]
    rcases he with he|he|he
    · rw [(Hull.sub_ok (Hull.times_ok (Hull.num 256) ht) Hull.first).not_above
        (by linarith only [he])]
      rfl
    · rw [(Hull.mark 2048 29 ht).not_below (by linarith only [he]),Bool.and_false]
      rfl
    rw [(Hull.mark 64 7 hd).not_below (by linarith only [he]),Bool.and_false])
  exact i.rock.above hi

lemma Zone.remote (h : Zone k t) (hk : 19/2≤k)
    (he : 21/2≤k ∨ t≤7/1024 ∨ 21/2048≤t) : 0<U k t := by
  obtain ⟨A,T,D,i,hi⟩ := h.screened (skip:=Hull.outside) (test:=Hull.plusU) cert_excluded (by
    intro T D ht hd
    rw [Hull.outside,Hull.after ht hd h.pos hk,Bool.false_or]
    rcases he with he|he|he
    · rw [Hull.past ht hd h.pos he]
      rfl
    · rw [(Hull.mark 2048 14 ht).not_above (by linarith only [he]),Bool.and_false]
      rfl
    rw [(Hull.mark 2048 21 ht).not_below (by linarith only [he]),Bool.and_false])
  exact i.rock.above hi

lemma Zone.starts (h : Zone k t) (hk : k≤21/2) (ht : t=15/2048) : 0<V k t := by
  obtain ⟨A,T,D,i,hi⟩ := h.screened (skip:=Hull.lower) (test:=Hull.plusV) cert_start (by
    intro T D ht' hd
    rw [Hull.lower,Hull.through ht' hd h.pos hk,
      (Hull.mark 2048 15 ht').not_miss (by linarith only [ht])]
    rfl)
  exact i.slide.above hi

lemma Zone.finishes (h : Zone k t) (hk : k≤19/2) (ht : t=19/2048) : V k t<0 := by
  obtain ⟨A,T,D,i,hi⟩ := h.screened (skip:=Hull.upper) (test:=Hull.minusV) cert_finish (by
    intro T D ht' hd
    rw [Hull.upper,Hull.before ht' hd h.pos hk,
      (Hull.mark 2048 19 ht').not_miss (by linarith only [ht])]
    rfl)
  exact i.slide.below hi

lemma Zone.soon (h : Zone k t) (hl : 19/2≤k) (hk : k≤21/2) (ht : t=33/4096) :
    V k t<0 := by
  obtain ⟨A,T,D,i,hi⟩ := h.screened (skip:=Hull.center) (test:=Hull.minusV) cert_short (by
    intro T D ht' hd
    rw [Hull.center,Hull.after ht' hd h.pos hl,Hull.through ht' hd h.pos hk,
      (Hull.mark 4096 33 ht').not_miss (by linarith only [ht])]
    rfl)
  exact i.slide.below hi

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
