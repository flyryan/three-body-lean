module

public import LineSign.Parcel

@[expose] public section
namespace LineSign

namespace Form

def terms (x : Form) : List ℤ → Form
  | [] => 0
  | [a] => .atom a
  | a::b::bs => .atom a + x * terms x (b::bs)

/-- Groups by ascending powers of the second and then the first variable. -/
def grid : List (List ℤ) → Form
  | [] => 0
  | [a] => terms left a
  | a::b::bs => terms left a + right * grid (b::bs)

end Form

end LineSign
