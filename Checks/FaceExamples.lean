/- SPDX-License-Identifier: Apache-2.0 -/
module

import NearSolver
-- The executable checks need the imported implementations in the interpreter.
meta import NearSolver

namespace MAP.Examples

open MAP.Backend MAP.Backend.Face

def testPair : Input := ([0,1],[(0,0,1)],[(11,0,1),(12,0,1)])
def testTri : Input := ([0,1,2],[],[(1,0,1),(2,1,2),(3,2,0)])
def testPar : Input := ([0,1],[],[(7,0,1),(8,0,1),(9,0,1)])
/- Reversing the relative prices changes the selected parallel label.
A zero-priced label fixed at zero stays out of the selected set. -/
#guard sparsify testPair ([1,1],2) == ([0,2],2)
#guard reduce ((testPair,2),true) [1,3] ([1,1],2) == ([2,0],2)
#guard jain (((testPair,2),[1,3]),([1,1],2)) == [11]
#guard jain (((testPair,2),[3,1]),([1,1],2)) == [12]
#guard jain (((testTri,1),[1,1,1]),([1,1,1],2)) == [1,2,3]
#guard jain (((testPar,2),[10,1,2]),([2,2,2],3)) == [8,9]
#guard jain (((testPar,2),[0,2,1]),([0,2,2],2)) == [8,9]
#guard jain (((([0],[],[]),4),[]),([],1)) == []

#guard nearRound (testPair,([1,4],5)) == [12]
#guard nearRound (testPair,([1,3],4)) == [12]
#guard nearRound (testPair,([1,1],2)) == [12]
#guard nearRound (testPar,([2,2,2],3)) == [8,9]
#guard nearRound (testTri,([1,1,1],1)) == [1,2,3]
#guard nearRound (([0],[],[]),([],1)) == []

end MAP.Examples
