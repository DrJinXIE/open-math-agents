-- Modified for the MO-444412 build. Imports and compatibility changes are recorded in audit/.
import OAI.Computability.BorderVNP.PackedCompilerRows
import OAI.Fused.W0001b

/-! # Shape and scalar bounds of an installed one-copy site table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing

/-- Both the fixed template shapes and the two numeric scales of the actual
one-copy tables are present in the final compiler input. -/
def Site.CompilerFields {D m : ℕ} {K : Type*} [Field K] (s : Site) (e : PaidIdentity K D m) (V U : ℕ) : Prop :=
  s.CompilerRows e ∧ s.SplitFields V U

end Packing.Inherited

end BorderVNP
end Computability
end OAI
