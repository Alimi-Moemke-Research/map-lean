/- SPDX-License-Identifier: Apache-2.0 -/
module

import FastSolver
import ForestSolver
import QuarterSolver
import PieceBackend
import Components
import SaturationBackend
import AllowedBackend
import MAP
-- The executable checks need the imported implementations in the interpreter.
meta import FastSolver
meta import ForestSolver
meta import QuarterSolver
meta import PieceBackend
meta import Components
meta import SaturationBackend
meta import AllowedBackend
meta import MAP

/-! Executable checks of the MAP algorithms and their auxiliary matching queries. -/
namespace MAP.Examples
open Cslib.Complexity

def oddCycle : Cslib.Complexity.Graph :=
  ⟨[0,1,2], [(0,1), (1,2), (2,0)]⟩

def oneIsolate : Cslib.Complexity.Graph :=
  ⟨[0,1,2], [(0,1), (1,0)]⟩

def fourCycle : Cslib.Complexity.Graph :=
  ⟨[0,1,2,3], [(0,1), (1,2), (2,3), (3,0)]⟩

#guard Backend.size oddCycle == 1
#guard Backend.size oneIsolate == 1
#guard oneIsolate.perfectMatching.isNone
#guard Backend.size fourCycle == 2
#guard fourCycle.perfectMatching.isSome

/-- Duplicate declarations do not duplicate vertices in the partition. -/
def pathThree : Cslib.Complexity.Graph :=
  ⟨[0,1,1,2], [(1,0), (1,2)]⟩

#guard Backend.exposableTest pathThree 0
#guard !Backend.exposableTest pathThree 1
#guard !Backend.exposableTest pathThree 3
#guard Backend.allowedTest pathThree 0 1
#guard !Backend.allowedTest pathThree 0 2
#guard !Backend.allowedTest oneIsolate 1 2
#guard (Backend.dNames pathThree).toFinset == {0,2}
#guard Backend.aNames pathThree == [1]
#guard Backend.cNames pathThree == []
#guard (Backend.cNames fourCycle).length == 4

/-- Both components need both vertices. Duplicate names are harmless. -/
def both : Backend.Separator.Data :=
  ([7,7,8], [(7,0),(7,1),(8,0),(8,1),(8,1)])

#guard (Backend.Separator.solve (both,[0,1,1])).toFinset == {0,1}
#guard Backend.Separator.solve (([5,6],[(5,0),(6,1)]),[0,1]) == [1]

#guard (Backend.dComponents pathThree).length == 2
#guard Backend.dComponents fourCycle == []
#guard (Backend.componentRows oneIsolate [0,1,1,2,7]).length == 2

/- Removing the central vertex exposes two singleton components. -/
#guard Backend.barrierA pathThree 1 == [1]
#guard Backend.barrierF pathThree 1 == [1]
#guard (Backend.allowedRows pathThree 1).toFinset == {[0],[2]}
#guard Backend.allowedRegion pathThree 1 == [0,1,2]

#guard Backend.criticalTest oddCycle
#guard !Backend.criticalTest fourCycle
#guard Backend.localPlan oddCycle == ([0,1,2],[])
#guard Backend.localPlan pathThree == ([0,1,2],[1,1])

open MAP.Backend

/-- A paid edge parallel to the only free edge must be selected. -/
def onePair : Input := ([0,1],[(0,0,1)],[(10,0,1)])
def halfPair : Input := ([0,1],[(0,0,1)],[(11,0,1),(12,0,1)])
def fourHalves : Input := ([0,1],[],[(1,0,1),(2,0,1),(3,0,1),(4,0,1)])

#guard solveMAP onePair == [10]
#guard roundHalf (onePair,[10],[]) == [10]
#guard roundHalf (halfPair,[],[11,12]) == [12]
#guard roundHalf (fourHalves,[],[1,2,3,4]) == [2,4]

/-- The two key spaces overlap. The two paid capacities sum to four. -/
def shared : Input := ([0,1],[(10,0,1)],[(10,0,1),(12,0,1)])
#guard roundQuarter (shared,[(10,1),(12,3)]) == [12]
#guard roundQuarter (shared,[(10,3),(12,1)]) == [12]
#guard WCut.roundWeights ((([0,1],shared.2.2),[(10,17),(12,15)]),32) == [(10,16),(12,16)]

/-- The cut isolating vertex one has capacity fourteen. -/
def triangle : WCut.WGraph := ([0,1,2],[(10,0,1),(22,0,2),(4,1,2)])
#guard WCut.testCut triangle 14
#guard !WCut.testCut triangle 15

/-- The two-block instance in Appendix A has an optimal two-link solution. -/
def twoBlocks : Input := ([0,1,2,3],[(0,0,1),(1,2,3)],[(7,0,2),(8,0,3),(9,1,2),(10,1,3)])
def threeRungs : Input := ([0,1,2,3,4,5],[(0,0,3),(1,1,4),(2,2,5)],
  [(11,0,1),(12,1,2),(13,2,0),(14,3,4),(15,4,5),(16,5,3)])

#guard solveFast onePair == [10]
#guard solveFast ([0,1],[],[(11,0,1),(12,0,1)]) == [11,12]
#guard solveFast ([0,1,2],[],[(5,0,1),(6,1,2),(7,2,0)]) == [5,6,7]
#guard solveFast twoBlocks == [8,9]
#guard solveFast threeRungs == [12,13,15,16]
#guard solveStrict onePair == [10]

/-- The two paid rows meeting the path interior can be dropped. -/
def freePath : Input := ([0,1,2],[(0,0,1),(1,1,2)],[(10,0,2),(11,0,1),(12,1,2)])
#guard compress freePath == ([0,2],[(0,0,2)],[(10,0,2)])
#guard solveForest freePath == [10]

end MAP.Examples
