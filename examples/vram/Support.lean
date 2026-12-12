import Anneal.MirSymExec.V2.Soundness.CoreCalls
open Anneal.MirSymExec.V2
example : isSymSupportedCoreCallV2 (.numSaturatingAdd .isize false) = false := rfl
example : isSymSupportedCoreCallV2 (.numSaturatingSub .isize false) = false := rfl
example : isSymSupportedCoreCallV2 (.numSaturatingMul .isize false) = false := rfl
