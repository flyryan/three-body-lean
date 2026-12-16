module

public import ThreeBody.SpaceRarityLock

/-! # Three short isolating intervals for the 41 to 59 split -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc.Slice

def tilt : Band := ⟨2382981052831263,2382981052831264⟩

def first : Patch :=
  ⟨⟨3004120052211,3004120052392⟩,⟨1517045053114,1517045053536⟩,
    ⟨1517045053478,1517045053480⟩,⟨1517045053169,1517045053172⟩⟩

def second : Patch :=
  ⟨⟨2274637235656,2274637235837⟩,⟨2954138736213,2954138736721⟩,
    ⟨2954138736662,2954138736665⟩,⟨2954138736270,2954138736273⟩⟩

def third : Patch :=
  ⟨⟨2040674356992,2040674357193⟩,⟨3469641429002,3469641429572⟩,
    ⟨3469641429510,3469641429513⟩,⟨3469641429061,3469641429065⟩⟩

theorem tilt_exact : tilt.contains (2743/324) := by
  norm_num [tilt,Band.contains,Band.unit]

set_option maxHeartbeats 4000000

lemma first_test : first.crosses tilt false=true := by
  decide +kernel

lemma first_limits : confines (first.image tilt) 592694056 592694058 10000000=true := by
  decide +kernel

theorem first_root : ∃ t, zero (2743/324) rock t ∧
    592694056/10000000<reading (2743/324) t ∧ reading (2743/324) t<592694058/10000000 := by
  have h := Patch.inside (by norm_num) tilt_exact first_test (by decide) first_limits
  simpa only [eqn,Nat.cast_ofNat] using h

lemma second_test : second.crosses tilt true=true := by
  decide +kernel

lemma second_limits : confines (second.image tilt) 810407318 810407319 10000000=true := by
  decide +kernel

theorem second_root : ∃ t, zero (2743/324) slide t ∧
    810407318/10000000<reading (2743/324) t ∧ reading (2743/324) t<810407319/10000000 := by
  have h := Patch.inside (by norm_num) tilt_exact second_test (by decide) second_limits
  simpa only [eqn,Nat.cast_ofNat] using h

lemma third_test : third.crosses tilt false=true := by
  decide +kernel

lemma third_limits : confines (third.image tilt) 954551842 954551844 10000000=true := by
  decide +kernel

theorem third_root : ∃ t, zero (2743/324) rock t ∧
    954551842/10000000<reading (2743/324) t ∧ reading (2743/324) t<954551844/10000000 := by
  have h := Patch.inside (by norm_num) tilt_exact third_test (by decide) third_limits
  simpa only [eqn,Nat.cast_ofNat] using h

end Arc.Slice

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
