import Sharper
import Source

#print axioms GP.Digits.Next.distribute
#print axioms GP.Digits.Next.initialStage
#print axioms GP.Digits.Next.partCount
#print axioms GP.Digits.Next.Stage.mass
#print axioms GP.Digits.Next.Stage.advance
#print axioms GP.Digits.Next.reachLevel
#print axioms GP.Digits.Next.flatCost
#print axioms GP.Digits.Next.pointExists
#print axioms GP.Digits.Next.onePair
#print axioms GP.Digits.Next.rowDown
#print axioms GP.Digits.Next.upperSize
#print axioms GP.Digits.Next.pointPositive
#print axioms GP.Digits.Next.toRound
#print axioms GP.Digits.Next.Layout.subPre
#print axioms GP.Digits.Next.Layout.subQ
#print axioms GP.Digits.Next.Layout.subU
#print axioms GP.Digits.Next.Layout.enough
#print axioms GP.Digits.Next.Layout.values
#print axioms GP.Digits.Next.Layout.step
#print axioms GP.Digits.Next.Layout.roomOK
#print axioms GP.Digits.Next.Layout.three
#print axioms GP.Digits.Next.Layout.wideOK
#print axioms GP.Digits.Next.Layout.firstSub
#print axioms GP.Digits.Next.Layout.digitOK
#print axioms GP.Digits.Next.Layout.budgetEq
#print axioms GP.Digits.Next.Layout.palette
#print axioms GP.Digits.Next.Layout.core
#print axioms GP.Digits.Next.changedSub
#print axioms GP.Digits.Next.Layout.keepCut
#print axioms GP.Digits.Next.Layout.keepPut
#print axioms GP.Digits.Next.Layout.effect
#print axioms GP.Digits.Next.Layout.equalBase
#print axioms GP.Digits.Next.Layout.toward
#print axioms GP.Digits.Next.Layout.pathOf
#print axioms GP.Digits.Next.Layout.ndq
#print axioms GP.Digits.Next.Layout.clear
#print axioms GP.Digits.Next.Layout.reduce
#print axioms GP.Digits.Next.Layout.increase
#print axioms GP.Digits.Next.Layout.tune
#print axioms GP.Digits.Next.measure
#print axioms GP.Digits.Next.sidePos
#print axioms GP.Digits.Next.Layout.concreteExists
#print axioms GP.Digits.Next.Layout.apart
#print axioms GP.Digits.Next.Layout.crossBlock
#print axioms GP.Digits.Next.Layout.charge
#print axioms GP.Digits.Next.Layout.fixCost
#print axioms GP.Digits.Next.Layout.space
#print axioms GP.Digits.Next.splitEdges
#print axioms GP.Digits.Next.upperRow
#print axioms GP.Digits.Next.sparseRow
#print axioms GP.Digits.Next.Layout.initialBound
#print axioms GP.Digits.Next.Layout.maximum
#print axioms GP.Digits.Next.divide
#print axioms GP.Digits.Next.atLeast
#print axioms GP.Digits.Next.batches
#print axioms GP.Digits.Next.detach
#print axioms GP.Digits.Next.headCost
#print axioms GP.Digits.Next.Layout.plant
#print axioms GP.Digits.Next.Layout.subLe
#print axioms GP.Digits.Next.Layout.noBase
#print axioms GP.Digits.Next.extendLevel
#print axioms GP.Digits.Next.vanish
#print axioms GP.Digits.Next.balancedLevel
#print axioms GP.Digits.Next.markerExists
#print axioms GP.Digits.Next.compareMarker
#print axioms GP.Digits.Next.elemUpper
#print axioms GP.Digits.Next.pointRow
#print axioms GP.Digits.Next.Layout.origin
#print axioms GP.Digits.Next.Layout.minimum
#print axioms GP.Digits.Next.Layout.regular
#print axioms GP.Digits.Next.sparseSharp
#print axioms GP.Digits.Next.emptyCore
#print axioms GP.Digits.Next.shortPath
#print axioms GP.Digits.Next.toCores
#print axioms GP.Digits.Next.deriveInputs
#print axioms GP.Digits.Next.holes34
#print axioms GP.Digits.Next.triangles
#print axioms GP.Digits.Next.fours
#print axioms GP.Digits.Next.counts34
#print axioms GP.Digits.Next.sweep
#print axioms GP.Digits.Next.beyondTop
#print axioms GP.Digits.Next.linkBox
#print axioms GP.Digits.Next.subHoles
#print axioms GP.Digits.Next.equalHoles
#print axioms GP.Digits.Next.census
#print axioms GP.Digits.Next.coarse
#print axioms GP.Digits.Next.bandFine
#print axioms GP.Digits.Next.totalInterior
#print axioms GP.Digits.Next.sumBands
#print axioms GP.Digits.Next.inside34
#print axioms GP.Digits.Next.insideTriangles
#print axioms GP.Digits.Next.insideFours
#print axioms GP.Digits.Next.recoverAll
#print axioms GP.Digits.Next.lowerZone
#print axioms GP.Digits.Next.lowUnconditional
#print axioms GP.Digits.Next.triangleLower
#print axioms GP.Digits.Next.fourLower
#print axioms GP.Digits.Next.triangleHole
#print axioms GP.Digits.Next.fourHoles
#print axioms GP.Digits.Next.pointThree
#print axioms GP.Digits.Next.pointFour
#print axioms GP.Digits.Next.denseThree
#print axioms GP.Digits.Next.denseFour
#print axioms GP.Digits.Next.pointIdentity
#print axioms GP.Digits.Next.toNamed
#print axioms GP.Digits.Next.firstMin
#print axioms GP.Digits.Next.removeEmpty
#print axioms GP.Digits.Next.fromNamed
#print axioms GP.Digits.Next.equivalent
#print axioms GP.Digits.Next.fullFromMinimum
#print axioms GP.Digits.Next.fewEnd
#print axioms GP.Digits.Next.lowerSweep
#print axioms GP.Digits.Next.strongerLow
#print axioms GP.Digits.Next.trianglesSevenHalves
#print axioms GP.Digits.Next.intTangent
#print axioms GP.Digits.Next.intSharp
#print axioms GP.Digits.Next.totalTangent
#print axioms GP.Digits.Next.totalSharp
#print axioms GP.Digits.Next.unitLoss
#print axioms GP.Digits.Next.firstThreshold
#print axioms GP.Digits.Next.strictlyAboveTuran
#print axioms GP.Digits.Next.balancedMax
#print axioms GP.Digits.Next.upperTuran
#print axioms GP.Digits.Next.enoughVertices
#print axioms GP.Digits.Next.lowerFormula
#print axioms GP.Digits.Next.lawEquivalent
#print axioms GP.Digits.Next.allRows

#print GP.Digits.Next.Stage
#print GP.Digits.Next.Point
#print GP.Digits.Next.Canonical
#print GP.Digits.Next.NamedMinimum
#print GP.Digits.Next.Extremal
#print GP.Digits.Next.FiniteMinimumLaw
#print GP.Digits.Next.Marker
#print GP.Digits.Next.Inside
#print GP.Digits.Next.interiorRow
#print GP.Digits.Next.interiorH
#print GP.Digits.Next.lowerH
#check GP.Digits.Next.pointRow
#check GP.Digits.Next.toRound
#check GP.Digits.Next.toCores
#check GP.Digits.Next.equivalent
#check GP.Digits.Next.triangles
#check GP.Digits.Next.fours
#check GP.Digits.Next.insideTriangles
#check GP.Digits.Next.insideFours
#check GP.Digits.Next.lowerZone
#check GP.Digits.Next.trianglesSevenHalves
#check GP.Digits.Next.fourLower
#check GP.Digits.Next.recoverAll
#check GP.Digits.Next.fullFromMinimum
#check GP.Digits.Next.counts34
#check GP.Digits.Next.firstThreshold
#check GP.Digits.Next.strictlyAboveTuran
#check GP.Digits.Next.upperTuran
#check GP.Digits.Next.lawEquivalent
#check GP.Digits.Next.allRows
