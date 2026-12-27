import HereditaryCheck

/-! Concrete four-sets for the averaging bound on 12 points.
See the design constructions in Through nine, section 10. -/
namespace TightFamilies.Design
open Finset
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

def blocks12 : List (Finset (Fin 12)) := [
  {0, 5, 6, 11},
  {0, 5, 7, 10},
  {0, 5, 8, 9},
  {1, 4, 6, 11},
  {1, 4, 7, 10},
  {1, 4, 8, 9},
  {2, 3, 6, 11},
  {2, 3, 7, 10},
  {2, 3, 8, 9},
  {1, 5, 7, 11},
  {1, 5, 6, 8},
  {1, 5, 9, 10},
  {0, 2, 7, 11},
  {0, 2, 6, 8},
  {0, 2, 9, 10},
  {3, 4, 7, 11},
  {3, 4, 6, 8},
  {3, 4, 9, 10},
  {2, 5, 8, 11},
  {2, 5, 7, 9},
  {2, 5, 6, 10},
  {1, 3, 8, 11},
  {1, 3, 7, 9},
  {1, 3, 6, 10},
  {0, 4, 8, 11},
  {0, 4, 7, 9},
  {0, 4, 6, 10},
  {3, 5, 9, 11},
  {3, 5, 8, 10},
  {3, 5, 6, 7},
  {2, 4, 9, 11},
  {2, 4, 8, 10},
  {2, 4, 6, 7},
  {0, 1, 9, 11},
  {0, 1, 8, 10},
  {0, 1, 6, 7},
  {4, 5, 10, 11},
  {4, 5, 6, 9},
  {4, 5, 7, 8},
  {0, 3, 10, 11},
  {0, 3, 6, 9},
  {0, 3, 7, 8},
  {1, 2, 10, 11},
  {1, 2, 6, 9},
  {1, 2, 7, 8},
  {1, 2, 3, 4},
  {7, 8, 9, 10},
  {0, 2, 3, 5},
  {6, 8, 9, 11},
  {0, 1, 4, 5},
  {6, 7, 10, 11}]

theorem data12 : checkRows blocks12 = true := by
  decide +kernel

theorem size12 : blocks12.length = 51 := by rfl

end TightFamilies.Design
