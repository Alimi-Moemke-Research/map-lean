/- SPDX-License-Identifier: Apache-2.0 -/
module

import GridSolver
import SparseSolver
import SupportSolver
-- The executable checks need the imported implementations in the interpreter.
meta import GridSolver
meta import SparseSolver
meta import SupportSolver

namespace MAP.AppendixTests
open MAP.Backend

def par : Input := ([0,1], [], [(7,0,1),(8,0,1),(9,0,1)])
def p : Face.Point := ([2,2,2],3)
def one : Input := ([0,1],[(0,0,1)],[(3,0,1),(4,0,1)])

/- The positive-support solver must distinguish the two parallel keys. -/
#guard Support.solve (one,([1,0],1)) == [3]
#guard Support.solve (one,([0,5],5)) == [4]

/- The quotient cut has three medium links. A single promotion suffices. -/
#guard Thin.denoms p == [4,8,16]
#guard Thin.three par p 4 == []
#guard Thin.hit par p 4 [] == [7]
#guard Thin.atThreshold par p 4 == [7,9]
#guard Thin.solve (par,p) == [8,9]
#guard Saving.solve (one,([1,1],2)) == [3]

/- One violated cut raises all its paid coordinates. When a trial is
feasible, the incumbent keeps the cheaper vector before the decrement. -/
#guard Grid.step one (Grid.start one) == ([1,1],(Grid.start one).2)
#guard Grid.step one ([(Grid.D one : ℤ),0],(Grid.start one).2) ==
  ([(Grid.D one : ℤ) - 1,0],[(Grid.D one : ℤ),0])

end MAP.AppendixTests
