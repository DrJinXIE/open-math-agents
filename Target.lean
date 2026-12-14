import OMAStatements.S_mo_444412
import AllLinked

/-!
Left to Solve, mo-444412, exact comparison against the upstream order-three statement.
XIE JIN (@DrJinXIE), with substantial assistance from OpenAI Codex.

The extra import supplies a locally checked multi-module proof. This is an
external verification target, not a file for the single-file checker.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444412.main) := by
  exact Geo.explicit_negative

#check OMA.disproof
#print axioms OMA.disproof
#print axioms Geo.arbitrarily_close
