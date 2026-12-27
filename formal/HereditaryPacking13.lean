import HereditaryCheck

/-! Concrete four-sets for the averaging bound on 13 points.
See the design constructions in Through nine, section 10. -/
namespace TightFamilies.Design
open Finset
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

def blocks13 : List (Finset (Fin 13)) := [
  {0, 1, 2, 6},
  {0, 2, 4, 10},
  {0, 1, 3, 4},
  {0, 1, 5, 10},
  {0, 3, 7, 10},
  {0, 1, 7, 8},
  {0, 1, 11, 12},
  {0, 5, 6, 11},
  {0, 2, 5, 7},
  {0, 2, 9, 11},
  {0, 3, 6, 9},
  {1, 3, 5, 9},
  {2, 3, 4, 8},
  {2, 4, 6, 12},
  {2, 3, 5, 6},
  {2, 3, 7, 12},
  {2, 5, 9, 12},
  {2, 3, 9, 10},
  {1, 2, 3, 11},
  {2, 4, 7, 9},
  {2, 5, 8, 11},
  {3, 5, 7, 11},
  {4, 5, 6, 10},
  {0, 4, 6, 8},
  {4, 5, 7, 8},
  {0, 4, 5, 9},
  {0, 4, 7, 11},
  {4, 5, 11, 12},
  {1, 2, 4, 5},
  {1, 4, 9, 10},
  {4, 6, 9, 11},
  {6, 7, 8, 12},
  {2, 6, 8, 10},
  {6, 7, 9, 10},
  {2, 6, 7, 11},
  {1, 5, 6, 7},
  {3, 4, 6, 7},
  {3, 6, 11, 12},
  {1, 3, 6, 8},
  {1, 6, 9, 12},
  {1, 7, 9, 11},
  {0, 8, 9, 10},
  {4, 8, 10, 12},
  {8, 9, 11, 12},
  {1, 4, 8, 11},
  {1, 2, 8, 9},
  {3, 7, 8, 9},
  {5, 6, 8, 9},
  {3, 5, 8, 10},
  {0, 3, 8, 11},
  {2, 10, 11, 12},
  {0, 6, 10, 12},
  {1, 6, 10, 11},
  {3, 4, 10, 11},
  {5, 9, 10, 11},
  {7, 8, 10, 11},
  {1, 2, 7, 10},
  {1, 3, 10, 12},
  {5, 7, 10, 12},
  {0, 2, 8, 12},
  {1, 5, 8, 12},
  {3, 4, 9, 12},
  {0, 3, 5, 12},
  {0, 7, 9, 12},
  {1, 4, 7, 12}]

theorem data13 : checkRows blocks13 = true := by
  decide +kernel

theorem size13 : blocks13.length = 65 := by rfl

end TightFamilies.Design
