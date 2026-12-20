import FieldEnergyFinal
open Three Three.RealPhase Three.RealPhase.Data

#print Three.ScaleScalar.Mass
#print Three.ScaleScalar.Geometry
#print Three.ScaleScalar.Universal
#print Three.ScaleScalar.Example
#print Three.ScaleScalar.factor
#print Three.FieldEnergy.AtSize
#print Three.FieldEnergy.chooseSize
#print Three.FieldEnergy.Near

#check Three.ScaleScalar.const_mem
#print axioms Three.ScaleScalar.const_mem
#check Three.ScaleScalar.var_mem
#print axioms Three.ScaleScalar.var_mem
#check Three.ScaleScalar.over_induction
#print axioms Three.ScaleScalar.over_induction
#check Three.ScaleScalar.phase_var
#print axioms Three.ScaleScalar.phase_var
#check Three.ScaleScalar.phase_const
#print axioms Three.ScaleScalar.phase_const
#check Three.ScaleScalar.length_mem
#print axioms Three.ScaleScalar.length_mem
#check Three.ScaleScalar.inverse_mem
#print axioms Three.ScaleScalar.inverse_mem
#check Three.ScaleScalar.Mass.couples
#print axioms Three.ScaleScalar.Mass.couples
#check Three.ScaleScalar.Mass.left
#print axioms Three.ScaleScalar.Mass.left
#check Three.ScaleScalar.Mass.right
#print axioms Three.ScaleScalar.Mass.right
#check Three.ScaleScalar.pos_mem
#print axioms Three.ScaleScalar.pos_mem
#check Three.ScaleScalar.vel_mem
#print axioms Three.ScaleScalar.vel_mem
#check Three.ScaleScalar.radial_mem
#print axioms Three.ScaleScalar.radial_mem
#check Three.ScaleScalar.Mass.term
#print axioms Three.ScaleScalar.Mass.term
#check Three.ScaleScalar.Mass.generator
#print axioms Three.ScaleScalar.Mass.generator
#check Three.ScaleScalar.block_mem
#print axioms Three.ScaleScalar.block_mem
#check Three.ScaleScalar.letter
#print axioms Three.ScaleScalar.letter
#check Three.ScaleScalar.differentiate
#print axioms Three.ScaleScalar.differentiate
#check Three.ScaleScalar.step
#print axioms Three.ScaleScalar.step
#check Three.ScaleScalar.iterates
#print axioms Three.ScaleScalar.iterates
#check Three.ScaleScalar.Track.constant
#print axioms Three.ScaleScalar.Track.constant
#check Three.ScaleScalar.Track.param
#print axioms Three.ScaleScalar.Track.param
#check Three.ScaleScalar.Track.change
#print axioms Three.ScaleScalar.Track.change
#check Three.ScaleScalar.Track.add
#print axioms Three.ScaleScalar.Track.add
#check Three.ScaleScalar.Track.mul
#print axioms Three.ScaleScalar.Track.mul
#check Three.ScaleScalar.Track.neg
#print axioms Three.ScaleScalar.Track.neg
#check Three.ScaleScalar.Track.sub
#print axioms Three.ScaleScalar.Track.sub
#check Three.ScaleScalar.Track.survives
#print axioms Three.ScaleScalar.Track.survives
#check Three.ScaleScalar.moving
#print axioms Three.ScaleScalar.moving
#check Three.ScaleScalar.pivot
#print axioms Three.ScaleScalar.pivot
#check Three.ScaleScalar.lifts_at
#print axioms Three.ScaleScalar.lifts_at
#check Three.ScaleScalar.Geometry.symbol
#print axioms Three.ScaleScalar.Geometry.symbol
#check Three.ScaleScalar.Geometry.initial
#print axioms Three.ScaleScalar.Geometry.initial
#check Three.ScaleScalar.at_launch
#print axioms Three.ScaleScalar.at_launch
#check Three.ScaleScalar.jet
#print axioms Three.ScaleScalar.jet
#check Three.ScaleScalar.combination
#print axioms Three.ScaleScalar.combination
#check Three.ScaleScalar.word_mem
#print axioms Three.ScaleScalar.word_mem
#check Three.ScaleScalar.split
#print axioms Three.ScaleScalar.split
#check Three.ScaleScalar.exact_at
#print axioms Three.ScaleScalar.exact_at
#check Three.ScaleScalar.independent
#print axioms Three.ScaleScalar.independent
#check Three.ScaleScalar.trace
#print axioms Three.ScaleScalar.trace
#check Three.ScaleScalar.in_A
#print axioms Three.ScaleScalar.in_A
#check Three.ScaleScalar.rat
#print axioms Three.ScaleScalar.rat
#check Three.ScaleScalar.irrational
#print axioms Three.ScaleScalar.irrational
#check Three.ScaleScalar.length_alg
#print axioms Three.ScaleScalar.length_alg
#check Three.ScaleScalar.geometry
#print axioms Three.ScaleScalar.geometry
#check Three.ScaleScalar.rational_coords
#print axioms Three.ScaleScalar.rational_coords
#check Three.ScaleScalar.exact_clock
#print axioms Three.ScaleScalar.exact_clock
#check Three.ScaleScalar.decimal
#print axioms Three.ScaleScalar.decimal
#check Three.ScaleScalar.transcends
#print axioms Three.ScaleScalar.transcends
#check Three.ScaleScalar.affine
#print axioms Three.ScaleScalar.affine
#check Three.ScaleScalar.near_one
#print axioms Three.ScaleScalar.near_one
#check Three.ScaleScalar.universal
#print axioms Three.ScaleScalar.universal
#check Three.ScaleScalar.dense
#print axioms Three.ScaleScalar.dense
#check Three.ScaleScalar.named
#print axioms Three.ScaleScalar.named
#check Three.ScaleScalar.band_coords
#print axioms Three.ScaleScalar.band_coords
#check Three.ScaleScalar.band
#print axioms Three.ScaleScalar.band
#check Three.ScaleScalar.both
#print axioms Three.ScaleScalar.both
#check Three.ScaleScalar.adjacent
#print axioms Three.ScaleScalar.adjacent
#check Three.ScaleScalar.mass_first
#print axioms Three.ScaleScalar.mass_first
#check Three.ScaleScalar.mass_second
#print axioms Three.ScaleScalar.mass_second
#check Three.ScaleScalar.side
#print axioms Three.ScaleScalar.side
#check Three.ScaleScalar.pair₁
#print axioms Three.ScaleScalar.pair₁
#check Three.ScaleScalar.pair₂
#print axioms Three.ScaleScalar.pair₂
#check Three.ScaleScalar.binding₁
#print axioms Three.ScaleScalar.binding₁
#check Three.ScaleScalar.binding₂
#print axioms Three.ScaleScalar.binding₂
#check Three.ScaleScalar.kinetic₁
#print axioms Three.ScaleScalar.kinetic₁
#check Three.ScaleScalar.kinetic₂
#print axioms Three.ScaleScalar.kinetic₂
#check Three.ScaleScalar.energy₁
#print axioms Three.ScaleScalar.energy₁
#check Three.ScaleScalar.energy₂
#print axioms Three.ScaleScalar.energy₂
#check Three.ScaleScalar.angular₁
#print axioms Three.ScaleScalar.angular₁
#check Three.ScaleScalar.angular₂
#print axioms Three.ScaleScalar.angular₂
#check Three.ScaleScalar.windows
#print axioms Three.ScaleScalar.windows
#check Three.ScaleScalar.rising
#print axioms Three.ScaleScalar.rising
#check Three.ScaleScalar.explicit_pair
#print axioms Three.ScaleScalar.explicit_pair
#check Three.ScaleScalar.negative
#print axioms Three.ScaleScalar.negative
#check Three.ScaleScalar.positive
#print axioms Three.ScaleScalar.positive
#check Three.FieldEnergy.entries
#print axioms Three.FieldEnergy.entries
#check Three.FieldEnergy.square
#print axioms Three.FieldEnergy.square
#check Three.FieldEnergy.kinetic
#print axioms Three.FieldEnergy.kinetic
#check Three.FieldEnergy.potential
#print axioms Three.FieldEnergy.potential
#check Three.FieldEnergy.algebraic
#print axioms Three.FieldEnergy.algebraic
#check Three.FieldEnergy.root
#print axioms Three.FieldEnergy.root
#check Three.FieldEnergy.clocks
#print axioms Three.FieldEnergy.clocks
#check Three.FieldEnergy.covers
#print axioms Three.FieldEnergy.covers
#check Three.FieldEnergy.certifies
#print axioms Three.FieldEnergy.certifies
#check Three.FieldEnergy.exact_product
#print axioms Three.FieldEnergy.exact_product
#check Three.FieldEnergy.algebraic_energy
#print axioms Three.FieldEnergy.algebraic_energy
#check Three.FieldEnergy.choice
#print axioms Three.FieldEnergy.choice
#check Three.FieldEnergy.at_unit
#print axioms Three.FieldEnergy.at_unit
#check Three.FieldEnergy.bounds
#print axioms Three.FieldEnergy.bounds
#check Three.FieldEnergy.nearby
#print axioms Three.FieldEnergy.nearby
#check Three.FieldEnergy.one
#print axioms Three.FieldEnergy.one
#check Three.FieldEnergy.two
#print axioms Three.FieldEnergy.two
#check Three.FieldEnergy.band
#print axioms Three.FieldEnergy.band
#check Three.FieldEnergy.both
#print axioms Three.FieldEnergy.both
