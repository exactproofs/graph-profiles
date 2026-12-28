import Checks
import ScalarBounds
import Fans
import Tile
import Fit
import Budget
import Higher
import Strips
import Rounding
import NoLog
import Rate
import Edit
import Four
import Connect
import Repair
import Ends
import Parts
import Delete
import LowerB
import Cubes
import Scaled
import Width
import Goodman
import Triangle
import Extremes
import Weights
import Sectors
import Bridge
import Counting

#print axioms RowBounds.Digits.digits
#print axioms RowBounds.Digits.spoke_bound
#print axioms RowBounds.Digits.helper_bound
#print axioms RowBounds.Digits.tile_cost
#print axioms RowBounds.Digits.room
#print axioms RowBounds.Digits.balanced
#print axioms RowBounds.Digits.fill
#print axioms RowBounds.Digits.four
#print axioms RowBounds.Digits.overlap
#print axioms RowBounds.Digits.bridge
#print axioms RowBounds.Digits.threshold
#print axioms RowBounds.Digits.fails649
#print axioms RowBounds.Digits.uniform
#print axioms RowBounds.Digits.rectangle
#print axioms RowBounds.Digits.exact_tile
#print axioms RowBounds.Digits.no_four
#print axioms RowBounds.Digits.four_count
#print axioms GP.Digits.Fans.build
#print axioms GP.Digits.segMem
#print axioms GP.Digits.descMem
#print axioms GP.Digits.select
#print axioms GP.Digits.leftFree
#print axioms GP.Digits.rightFree
#print axioms GP.Digits.fanStep
#print axioms GP.Digits.fanBlock
#print axioms GP.Digits.tile
#print axioms GP.Digits.sides
#print axioms GP.Digits.costStrip
#print axioms GP.Digits.finish
#print axioms GP.Digits.Fit.reduce
#print axioms GP.Digits.innerA
#print axioms GP.Digits.sqrtExists
#print axioms GP.Digits.cancelPos
#print axioms GP.Digits.budget
#print axioms GP.Digits.orderPower
#print axioms GP.Digits.orderRoot
#print axioms GP.Digits.powerCut
#print axioms GP.Digits.down
#print axioms GP.Digits.uniformInner
#print axioms GP.Digits.allTargets
#print axioms GP.Digits.narrow
#print axioms GP.Digits.oneStrip
#print axioms GP.Digits.topCount
#print axioms GP.Digits.unionUniform
#print axioms GP.Digits.discardedA
#print axioms GP.Digits.first
#print axioms GP.Digits.squared
#print axioms GP.Digits.squares
#print axioms GP.Digits.squareAM
#print axioms GP.Digits.tangent
#print axioms GP.Digits.cauchy
#print axioms GP.Digits.closeSquare
#print axioms GP.Digits.nearTangent
#print axioms GP.Digits.partsId
#print axioms GP.Digits.leftComparison
#print axioms GP.Digits.rightComparison
#print axioms GP.Digits.fromStrips
#print axioms GP.Digits.retained
#print axioms GP.Digits.upperA
#print axioms GP.Digits.noLog
#print axioms GP.Digits.rootExists
#print axioms GP.Digits.rootSpec
#print axioms GP.Digits.rootBounds
#print axioms GP.Digits.applyRate
#print axioms GP.Digits.holesRate
#print axioms GP.Digits.pairsRate
#print axioms GP.Digits.cutEdge
#print axioms GP.Digits.putEdge
#print axioms GP.Digits.Change.ne
#print axioms GP.Digits.Change.le
#print axioms GP.Digits.Change.effect
#print axioms GP.Digits.Change.onSub
#print axioms GP.Digits.subCount
#print axioms GP.Digits.witnessEdge
#print axioms GP.Digits.Change.replace
#print axioms GP.Digits.Change.gain
#print axioms GP.Digits.Change.keep
#print axioms GP.Digits.commonLeft
#print axioms GP.Digits.commonRight
#print axioms GP.Digits.saturated
#print axioms GP.Digits.allSame
#print axioms GP.Digits.canSelect
#print axioms GP.Digits.digitsPair
#print axioms GP.Digits.localFour
#print axioms GP.Digits.allowedCut
#print axioms GP.Digits.allowedPut
#print axioms GP.Digits.baseEffect
#print axioms GP.Digits.move
#print axioms GP.Digits.connect
#print axioms GP.Digits.independentOfZero
#print axioms GP.Digits.clearPart
#print axioms GP.Digits.trim
#print axioms GP.Digits.expand
#print axioms GP.Digits.adjust
#print axioms GP.Digits.distinctDesc
#print axioms GP.Digits.descSplit
#print axioms GP.Digits.ordered
#print axioms GP.Digits.layout
#print axioms GP.Digits.crossSmall
#print axioms GP.Digits.crossBig
#print axioms GP.Digits.getSpace
#print axioms GP.Digits.cliqueCnt
#print axioms GP.Digits.upperEnd
#print axioms GP.Digits.matchLabels
#print axioms GP.Digits.place
#print axioms GP.Digits.colLength
#print axioms GP.Digits.colSmall
#print axioms GP.Digits.colCount
#print axioms GP.Digits.batch
#print axioms GP.Digits.roundedCore
#print axioms GP.Digits.sqCap
#print axioms GP.Digits.deletePrice
#print axioms GP.Digits.elemPerm
#print axioms GP.Digits.largest
#print axioms GP.Digits.prune
#print axioms GP.Digits.charge
#print axioms GP.Digits.lowerEnd
#print axioms GP.Digits.sparseEnd
#print axioms GP.Digits.newton
#print axioms GP.Digits.sqShift
#print axioms GP.Digits.cubeShift
#print axioms GP.Digits.squareLoss
#print axioms GP.Digits.roundMake
#print axioms GP.Digits.roundSum
#print axioms GP.Digits.roundSq
#print axioms GP.Digits.roundCube
#print axioms GP.Digits.roundMax
#print axioms GP.Digits.roundExact
#print axioms GP.Digits.roundEdges
#print axioms GP.Digits.cubeBalance
#print axioms GP.Digits.roundedWitness
#print axioms GP.Digits.densityWidth
#print axioms GP.Digits.sizeFacts
#print axioms GP.Digits.binThree
#print axioms GP.Digits.cliqueEnd
#print axioms GP.Digits.triangleB
#print axioms GP.Digits.catTotal
#print axioms GP.Digits.repTotal
#print axioms GP.Digits.moments
#print axioms GP.Digits.inequality
#print axioms GP.Digits.goodScale
#print axioms GP.Digits.tol
#print axioms GP.Digits.cutGoodman
#print axioms GP.Digits.cutSorted
#print axioms GP.Digits.denseMax
#print axioms GP.Digits.cutFraction
#print axioms GP.Digits.triangleInterval
#print axioms GP.Digits.coreSchedule
#print axioms GP.Digits.core650
#print axioms GP.Digits.coreRange
#print axioms GP.Digits.scheduleFromOrder
#print axioms GP.Digits.sparseExample
#print axioms GP.Digits.knotExample
#print axioms GP.Digits.denseExample
#print axioms GP.Digits.largeBox
#print axioms GP.Digits.binDiff
#print axioms GP.Digits.defStep
#print axioms GP.Digits.defFilter
#print axioms GP.Digits.denseCost
#print axioms GP.Digits.sparseCost
#print axioms GP.Digits.outskirts
#print axioms GP.Digits.weightStep
#print axioms GP.Digits.weightPower
#print axioms GP.Digits.weightData
#print axioms GP.Digits.overhead
#print axioms GP.Digits.reach
#print axioms GP.Digits.sector
#print axioms GP.Digits.interior
#print axioms GP.Digits.forLarge
#print axioms GP.Digits.whole
#print axioms GP.Digits.innerEdges
#print axioms GP.Digits.lowOfRound
#print axioms GP.Digits.fromRowInputs
#print axioms GP.Digits.missingFromRows
#print axioms GP.Digits.logTiny
#print axioms GP.Digits.reduce26
#print axioms GP.Digits.twoTermsFromRows
#print axioms GP.Digits.lowOrders
#print axioms GP.Digits.A34

#print GP.Digits.AboveLower
#print GP.Digits.BelowUpper
#check GP.Digits.triangleInterval
#check GP.Digits.allTargets
#print GP.Digits.inputs
#print GP.Digits.Low
#print GP.Digits.Prior
#check GP.Digits.noLog
#check GP.Digits.holesRate
#check GP.Digits.pairsRate
#check GP.Digits.coreSchedule
#print GP.Digits.RowCores
#print GP.Digits.RowRounding
#print GP.Digits.RowInputs
#print GP.Digits.Formula26
#check GP.Digits.missingFromRows
#check GP.Digits.twoTermsFromRows
#check GP.Digits.A34
#check GP.Digits.scheduleFromOrder
