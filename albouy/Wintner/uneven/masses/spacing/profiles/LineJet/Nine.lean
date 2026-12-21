module

public import LineJet.Pattern

@[expose] public section
noncomputable section
namespace LineJet.Pattern
open Expr

set_option maxRecDepth 3300
set_option maxHeartbeats 10000000

def high9 :=
   rat (-17371) 141120 * atom 5^4 * atom 13^2 * atom 17 +
   rat (157) 141120 * atom 5^4 * atom 13^2 * atom 19 +
   rat (-16033) 70560 * atom 5^4 * atom 13 * atom 17^2 +
   rat (73) 25200 * atom 5^4 * atom 13 * atom 17 * atom 19 +
   rat (1) 20160 * atom 5^4 * atom 13 * atom 19^2 +
   rat (-155) 1344 * atom 5^4 * atom 17^3 +
   rat (4439) 352800 * atom 5^4 * atom 17^2 * atom 19 +
   rat (-53) 44100 * atom 5^4 * atom 17 * atom 19^2 +
   rat (1) 35280 * atom 5^4 * atom 19^3 +
   rat (-2393) 7560 * atom 5^3 * atom 7 * atom 13^2 +
   rat (-5881) 6615 * atom 5^3 * atom 7 * atom 13 * atom 17 +
   rat (233) 26460 * atom 5^3 * atom 7 * atom 13 * atom 19 +
   rat (-1213) 7560 * atom 5^3 * atom 7 * atom 17^2 +
   rat (383) 17640 * atom 5^3 * atom 7 * atom 17 * atom 19 +
   rat (-37) 26460 * atom 5^3 * atom 7 * atom 19^2 +
   rat (-1087) 7560 * atom 5^3 * atom 13^2 * atom 37 +
   rat (2921) 7560 * atom 5^3 * atom 13 * atom 17 * atom 37 +
   rat (-71) 12096 * atom 5^3 * atom 13 * atom 19 * atom 37 +
   rat (9481) 52920 * atom 5^3 * atom 13 * atom 29 +
   rat (-127) 5292 * atom 5^3 * atom 13 * atom 31 +
   rat (-391) 1512 * atom 5^3 * atom 13 * atom 43 +
   rat (161) 216 * atom 5^3 * atom 17^2 * atom 37 +
   rat (-47) 5040 * atom 5^3 * atom 17 * atom 19 * atom 37 +
   rat (4) 63 * atom 5^3 * atom 17 * atom 29 +
   rat (-169) 5040 * atom 5^3 * atom 17 * atom 31 +
   rat (-5959) 3780 * atom 5^3 * atom 17 * atom 43 +
   rat (-1) 2880 * atom 5^3 * atom 19^2 * atom 37 +
   rat (121) 26460 * atom 5^3 * atom 19 * atom 29 +
   rat (-43) 105840 * atom 5^3 * atom 19 * atom 31 +
   rat (583) 15120 * atom 5^3 * atom 19 * atom 43 +
   rat (-391) 504 * atom 5^2 * atom 7^2 * atom 13 +
   rat (199) 168 * atom 5^2 * atom 7^2 * atom 17 +
   rat (-1) 56 * atom 5^2 * atom 7^2 * atom 19 +
   rat (124) 189 * atom 5^2 * atom 7 * atom 13 * atom 37 +
   rat (83) 36 * atom 5^2 * atom 7 * atom 17 * atom 37 +
   rat (-13) 756 * atom 5^2 * atom 7 * atom 19 * atom 37 +
   rat (25) 252 * atom 5^2 * atom 7 * atom 29 +
   rat (-11) 252 * atom 5^2 * atom 7 * atom 31 +
   rat (-77) 36 * atom 5^2 * atom 7 * atom 43 +
   rat (391) 2016 * atom 5^2 * atom 11 * atom 13 +
   rat (95) 96 * atom 5^2 * atom 11 * atom 17 +
   rat (-43) 2016 * atom 5^2 * atom 11 * atom 19 +
   rat (6611) 15120 * atom 5^2 * atom 13 * atom 41 +
   rat (217) 720 * atom 5^2 * atom 17 * atom 41 +
   rat (-17) 15120 * atom 5^2 * atom 19 * atom 41 +
   rat (-5) 36 * atom 5^2 * atom 23 +
   rat (-17) 72 * atom 5^2 * atom 29 * atom 37 +
   rat (1) 48 * atom 5^2 * atom 31 * atom 37 +
   rat (-47) 144 * atom 5^2 * atom 37 * atom 43 +
   rat (130) 81 * atom 5 * atom 7^3 +
   rat (55) 27 * atom 5 * atom 7^2 * atom 37 +
   rat (25) 18 * atom 5 * atom 7 * atom 11 +
   rat (10) 27 * atom 5 * atom 7 * atom 41 +
   rat (5) 36 * atom 5 * atom 11 * atom 37 +
   rat (-23) 162 * atom 5 * atom 47

theorem high9_check : checked high 6 high9=true := by decide +kernel

end LineJet.Pattern
