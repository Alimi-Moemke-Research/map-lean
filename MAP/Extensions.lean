/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SharperQuarter
public import MAP.TightHalf
public import MAP.SimpleGap
public import MAP.TwoPrices
public import MAP.ForestThreshold
public import MAP.ForestToughness
public import MAP.ForestScales
public import MAP.BoxRepair
public import MAP.MarkedCuts
public import MAP.CycleSavings
public import MAP.EightPairs
public import MAP.BoundedPrices
public import MAP.UniformRuns
public import MAP.PrefixPrices
public import MAP.SingletonRank
public import MAP.SharpChargeN
public import MAP.AllSupports
public import MAP.ForestStrictSharp
public import MAP.ForestLimit
public import MAP.PerfectReduction
public import MAP.JoinCost
public import MAP.CycleNoShort
public import MAP.CycleAsymptotic
public import MAP.GapSequence
public import MAP.AttachmentGraphOptima
public import MAP.AttachmentThreshold
public import MAP.AttachmentNetwork
public import MAP.LawEncoding

/-!
# Extensions to the matching augmentation results

The target includes the uniform-demand and price bounds, the singleton
rank criterion, the sparse-support and forest estimates, reduction to a
perfect free matching, the short-cycle bounds, the attachment family
and weighted rounding. It is separate from the original solver targets.
The existence theorems alone give no polynomial running-time certificate.
-/
