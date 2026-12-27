import Audit
open Lean
run_cmd do
  let env ← getEnv
  for n in [``optical_fiber,``no_regular_end_collar,``no_regular_product_slicing] do
    let some info := env.find? n | throwError "absent theorem {n}"
    let used := info.type.getUsedConstants
    for c in used do
      if let some idx := env.getModuleIdxFor? c then
        let mod := env.header.moduleNames[idx.toNat]!
        let root := mod.getRoot
        unless [`Init, `Lean, `Std, `Mathlib].contains root do
          throwError "unexpected constant {c} from {mod} in public statement {n}"
      else
        throwError "unexpected local constant {c} in public statement {n}"
    logInfo m!"{n}: checked {used.size} distinct constants, all from standard libraries."
