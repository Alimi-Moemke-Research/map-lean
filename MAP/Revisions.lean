/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.MainBound
public import MAP.RevCompress
public import MAP.RevHalfRun
public import MAP.RevLowerBound
public import MAP.RevLowerAttachment
public import MAP.RevAppRepair
public import MAP.RevAppJoin
public import MAP.RevAppDeletion

/-!
# Revised proofs for matching augmentation

The structural bound uses the elementary lift, the minimum-ear
characterization, exchange at a sink, and the contact partition.
The other imports cover the converse contraction inequality, the
lower-bound family, even rounding, and the appendix arguments.

For the encoded algorithms, see RevisedSolver, MAP.RevExchangeRun
and RevisedRounding.
-/
