module

public import ThreeBody.SpaceContactFiber

/-! # Complete binary data determine one lift up to the three circle rotations -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

variable {q : Phase}

lemma Valid.pair₁ (H : Valid M e p) (hz : r₁ p = 0) :
    r₂ p • P₂ p + r₃ p • P₃ p = 0 := by
  have h := H.weighted
  rw [hz,zero_smul,zero_add] at h
  exact h

theorem Valid.contact₁_turns (H : Valid M e p) (I : Valid M e q) (hp : 0 < R p)
    (hz : r₁ p = 0) (hx : pos M p = pos M q)
    (hy : (vel M p).2.2 = (vel M q).2.2) (hd : ray p.2.1 = ray q.2.1) :
    ∃ g : Turns, Space.rotate g p = q := by
  obtain ⟨a₁,a₂,a₃⟩ := H.same_radii I hx
  have hq : 0 < R q := by rw [R,← a₁,← a₂,← a₃]; exact hp
  have hz' := a₁.symm.trans hz
  obtain ⟨_,hj,hk,_⟩ := H.binary₁ hp hz
  have hm := momentum₃ M p
  rw [hy,momentum₃] at hm
  have hw := I.pair₁ hz'
  rw [← a₂,← a₃] at hw
  obtain ⟨h₂,h₃⟩ := pair_unique hj hk (H.pair₁ hz) hw hm.symm
  obtain ⟨g₁,u₁,w₁⟩ := H.short_turn₁ I hp hq hz hz' hd
  obtain ⟨g₂,u₂,w₂⟩ := H.far_turn₂ I hj hx h₂
  obtain ⟨g₃,u₃,w₃⟩ := H.far_turn₃ I hk hx h₃
  refine ⟨(g₁,g₂,g₃),?_⟩
  simp only [rotate_apply,turnTriple,u₁,u₂,u₃,w₁,w₂,w₃]

lemma Valid.pair₂ (H : Valid M e p) (hz : r₂ p = 0) :
    r₃ p • P₃ p + r₁ p • P₁ p = 0 := by
  have h := H.weighted
  rw [hz,zero_smul,add_zero,add_comm] at h
  exact h

theorem Valid.contact₂_turns (H : Valid M e p) (I : Valid M e q) (hp : 0 < R p)
    (hz : r₂ p = 0) (hx : pos M p = pos M q)
    (hy : (vel M p).1 = (vel M q).1) (hd : ray p.2.2.1 = ray q.2.2.1) :
    ∃ g : Turns, Space.rotate g p = q := by
  obtain ⟨a₁,a₂,a₃⟩ := H.same_radii I hx
  have hq : 0 < R q := by rw [R,← a₁,← a₂,← a₃]; exact hp
  have hz' := a₂.symm.trans hz
  obtain ⟨_,hj,hk,_⟩ := H.binary₂ hp hz
  have hm := momentum₁ M p
  rw [hy,momentum₁] at hm
  have hw := I.pair₂ hz'
  rw [← a₃,← a₁] at hw
  obtain ⟨h₃,h₁⟩ := pair_unique hj hk (H.pair₂ hz) hw hm.symm
  obtain ⟨g₂,u₂,w₂⟩ := H.short_turn₂ I hp hq hz hz' hd
  obtain ⟨g₃,u₃,w₃⟩ := H.far_turn₃ I hj hx h₃
  obtain ⟨g₁,u₁,w₁⟩ := H.far_turn₁ I hk hx h₁
  refine ⟨(g₁,g₂,g₃),?_⟩
  simp only [rotate_apply,turnTriple,u₁,u₂,u₃,w₁,w₂,w₃]

lemma Valid.pair₃ (H : Valid M e p) (hz : r₃ p = 0) :
    r₁ p • P₁ p + r₂ p • P₂ p = 0 := by
  have h := H.weighted
  rw [hz,zero_smul,add_zero] at h
  exact h

theorem Valid.contact₃_turns (H : Valid M e p) (I : Valid M e q) (hp : 0 < R p)
    (hz : r₃ p = 0) (hx : pos M p = pos M q)
    (hy : (vel M p).2.1 = (vel M q).2.1) (hd : ray p.2.2.2 = ray q.2.2.2) :
    ∃ g : Turns, Space.rotate g p = q := by
  obtain ⟨a₁,a₂,a₃⟩ := H.same_radii I hx
  have hq : 0 < R q := by rw [R,← a₁,← a₂,← a₃]; exact hp
  have hz' := a₃.symm.trans hz
  obtain ⟨_,hj,hk,_⟩ := H.binary₃ hp hz
  have hm := momentum₂ M p
  rw [hy,momentum₂] at hm
  have hw := I.pair₃ hz'
  rw [← a₁,← a₂] at hw
  obtain ⟨h₁,h₂⟩ := pair_unique hj hk (H.pair₃ hz) hw hm.symm
  obtain ⟨g₃,u₃,w₃⟩ := H.short_turn₃ I hp hq hz hz' hd
  obtain ⟨g₁,u₁,w₁⟩ := H.far_turn₁ I hj hx h₁
  obtain ⟨g₂,u₂,w₂⟩ := H.far_turn₂ I hk hx h₂
  refine ⟨(g₁,g₂,g₃),?_⟩
  simp only [rotate_apply,turnTriple,u₁,u₂,u₃,w₁,w₂,w₃]


end ThreeBody.Space
