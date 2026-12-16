module

public import ThreeBody.SpaceRarityBracketSigns

/-! # Kernel-checked rational locations for both transitions -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc.Slice
set_option maxHeartbeats 4000000

def west : Band := ⟨2745296657368961,2745296657368962⟩

def westBox : Patch :=
  ⟨⟨2198502174057,2198502174060⟩,⟨2917027545146,2917027545157⟩,
    ⟨2917027545154,2917027545156⟩,⟨2917027545147,2917027545150⟩⟩

lemma west_pin : west.contains (9753252987/1000000000) := by
  norm_num [west,Band.contains,Band.unit]

lemma west_test : westBox.detects west false=true := by
  decide +kernel

lemma west_sign : (westBox.residual west).below=true := by
  decide +kernel

def east : Band := ⟨2745296657650436,2745296657650437⟩

def eastBox : Patch :=
  ⟨⟨2198502173997,2198502174000⟩,⟨2917027545118,2917027545131⟩,
    ⟨2917027545127,2917027545129⟩,⟨2917027545119,2917027545123⟩⟩

lemma east_pin : east.contains (9753252988/1000000000) := by
  norm_num [east,Band.contains,Band.unit]

lemma east_test : eastBox.detects east false=true := by
  decide +kernel

lemma east_sign : (eastBox.residual east).above=true := by
  decide +kernel

def northwest : Band := ⟨2875289359498541,2875289359498542⟩

def northwestBox : Patch :=
  ⟨⟨2400198312236,2400198312285⟩,⟨2383304406201,2383304406344⟩,
    ⟨2383304406325,2383304406328⟩,⟨2383304406218,2383304406221⟩⟩

lemma northwest_pin : northwest.contains (10215079838/1000000000) := by
  norm_num [northwest,Band.contains,Band.unit]

lemma northwest_test : northwestBox.detects northwest true=true := by
  decide +kernel

lemma northwest_sign : (northwestBox.residual northwest).below=true := by
  decide +kernel

def northeast : Band := ⟨2875289360905916,2875289360905917⟩

def northeastBox : Patch :=
  ⟨⟨2400198311980,2400198312029⟩,⟨2383304405868,2383304406010⟩,
    ⟨2383304405991,2383304405994⟩,⟨2383304405884,2383304405887⟩⟩

lemma northeast_pin : northeast.contains (10215079843/1000000000) := by
  norm_num [northeast,Band.contains,Band.unit]

lemma northeast_test : northeastBox.detects northeast true=true := by
  decide +kernel

lemma northeast_sign : (northeastBox.residual northeast).above=true := by
  decide +kernel

end Arc.Slice

namespace Arc
open Slice

theorem Crossing.bounds {a : ℝ} (h : Crossing a) :
    9753252987/1000000000<a ∧ a<9753252988/1000000000 := by
  have hw : (9753252987/1000000000:ℝ)∈window := by norm_num [window]
  have he : (9753252988/1000000000:ℝ)∈window := by norm_num [window]
  exact ⟨(h.before hw).mp (Slice.upper (Patch.marker_bracket hw west_pin west_test) west_sign),
    (h.after he).mp (Slice.lower (Patch.marker_bracket he east_pin east_test) east_sign)⟩

theorem Fold.bounds {b : ℝ} (h : Fold b) :
    10215079838/1000000000<b ∧ b<10215079843/1000000000 := by
  exact ⟨Patch.fold_left h (by norm_num [window]) northwest_pin northwest_test northwest_sign,
    Patch.fold_right h (by norm_num [window]) northeast_pin northeast_test northeast_sign⟩

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
