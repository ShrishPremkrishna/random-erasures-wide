import Solution

/-! # Statements and axioms -/
open ErasureStatement
#check (balancedFamily_fiftieth : balancedFamily (1 / 50))
#check (balancedMean_fiftieth : balancedMean (1 / 50))
#check (refinedNICD_fiftieth : refinedNICD (1 / 50))
#check (oddMean_twentieth : oddMean (1 / 20))
#check (halfspaces_ninetenths : halfspaceBound (9 / 10))
#check (control_fiftieth : ¬ unbalancedMean (1 / 50))
#check (RandomErasures.verifiedMain : RandomErasures.main)
#check (RandomErasures.verifiedPredictions : RandomErasures.mainPredictions)
#check (RandomErasures.verifiedConjecture : RandomErasures.conjecture)
#check (RandomErasures.verifiedCorollary : RandomErasures.corollary)
#check (RandomErasures.verifiedFlips : RandomErasures.corollaryFlips)
#check (RandomErasures.not_withoutBalance : ¬ RandomErasures.withoutBalance)
#print axioms balancedFamily_fiftieth
#print axioms balancedMean_fiftieth
#print axioms refinedNICD_fiftieth
#print axioms oddMean_twentieth
#print axioms halfspaces_ninetenths
#print axioms control_fiftieth
#print axioms RandomErasures.verifiedMain
#print axioms RandomErasures.verifiedPredictions
#print axioms RandomErasures.verifiedConjecture
#print axioms RandomErasures.verifiedCorollary
#print axioms RandomErasures.verifiedFlips
#print axioms RandomErasures.not_withoutBalance
