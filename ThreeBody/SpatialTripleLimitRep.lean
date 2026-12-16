module

public import ThreeBody.SpatialTripleLimitPackets

/-! # Every velocity estimate obeys the same conservation laws and eventually becomes exact -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace TripleLimit
variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {f : ℝ → Triple3}
  {T s t u v G a b x y : ℝ} {n : ℕ}
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Enclosures (gap gap_pos)
variable {c : Code}

lemma settles (c : Code) :
    (∀ n, approx c n=0 ∨ approx c n=Names.value c) ∧
      ∀ᶠ n in atTop, approx c n=Names.value c := by
  classical
  by_cases h : Names.Seen c
  · have he : ∀ i < Nat.find h, ¬ Names.Stops c i := fun _ hi => Nat.find_min h hi
    have hn (n : ℕ) (hn : Nat.find h < n) : approx c n=Names.value c := by
      rw [approx,Names.after (Nat.find_spec h) he hn,Names.value,dite_eq_left h]
    constructor
    · intro n
      rcases lt_or_ge (Nat.find h) n with hl|hl
      · exact .inr (hn n hl)
      left
      rw [approx,Names.before (fun i hi => he i (hi.trans_le hl))]
      simp [Enclosures.read]
    exact (eventually_gt_atTop (Nat.find h)).mono hn
  have hz := Names.zero_iff.mpr (mt Names.seen_iff.mpr h)
  have he (n : ℕ) : approx c n=0 := by
    rw [approx,Names.before (fun i _ hi => h ⟨i,hi⟩)]
    simp [Enclosures.read]
  exact ⟨fun n => .inl (he n),Eventually.of_forall fun n => (he n).trans hz.symm⟩

theorem exact_velocity (c : Code) :
    (∀ᶠ n in atTop, decode (packet c n)=input c) ∧
    ∃ p : Packet, 0<p.2.2 ∧ input c=decode p := by
  have h : ∀ᶠ n in atTop, decode (packet c n)=input c := by
    filter_upwards [(settles c).2] with n hn
    rw [decode_packet,hn,input]
  obtain ⟨n,hn⟩ := h.exists
  exact ⟨h,packet c n,positive c n,hn.symm⟩

theorem accuracy (hg : 0<G) (c : Code) (n : ℕ) :
    Fixed G hg (input c) ∧ Fixed G hg (decode (packet c n)) ∧
      ‖input c-decode (packet c n)‖≤Enclosures.gap n := by
  rw [decode_packet,input]
  have h := Names.bound c
  refine ⟨fixed hg h,?_⟩
  rcases (settles c).1 n with hn|hn
  · rw [hn]
    refine ⟨fixed hg (by norm_num),(distance h).trans ?_⟩
    have hh : |Names.value c-approx c n|≤Enclosures.gap n := by
      simpa only [approx,Enclosures.Holds,Names.stream,Enclosures.read_one] using
        (Names.represents c).holds n
    rwa [hn,sub_zero] at hh
  rw [hn,sub_self,norm_zero]
  exact ⟨fixed hg h,(Enclosures.gap_pos _).le⟩

end TripleLimit
end ThreeBody.Space
