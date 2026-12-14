module

public import TrustAnnotations
meta import TrustAnnotations

@[expose] public section

/-!
# Tests for bridges

`bridge-cone.json` holds, by hand, the old version of `double` below: `fun n => n + n`, where the
current one is `2 * n`. `bridge_import` rebuilds it as `From0.OLD.…double`, with a goal
`From0.goal.…double`; a theorem proving the goal is a bridge, and the attributes refuse a theorem
that does not state it. `bridge-cone-signature.json` holds an old `triple` of one argument, `fun n => n`,
where the current one takes two: no goal can state them equal, so `bridge_import` states none, says so,
and still rebuilds the old version.
-/

open Lean

namespace TrustAnnotations.Test.Bridge

def double (n : Nat) : Nat := 2 * n

bridge_import "TrustAnnotations/Test/bridge-cone.json"

/-- info: fun n => n + n -/
#guard_msgs in
#eval show MetaM _ from do
  let some (.defnInfo v) := (← getEnv).find? `TrustAnnotations.Test.Bridge.From0.OLD.TrustAnnotations.Test.Bridge.double
    | throwError "no old copy"
  logInfo m!"{v.value}"

@[bridge] theorem double_bridge : From0.goal.TrustAnnotations.Test.Bridge.double := by
  intro n
  unfold From0.OLD.TrustAnnotations.Test.Bridge.double double
  omega

/--
info: bridge_goal TrustAnnotations.Test.Bridge.From0.goal.TrustAnnotations.Test.Bridge.double {"from":{"commit":"0","library":"TrustAnnotations","toolchain":"test"},"of":"TrustAnnotations.Test.Bridge.double","old":"TrustAnnotations.Test.Bridge.From0.OLD.TrustAnnotations.Test.Bridge.double","oldHash":"0123456789abcdef","relation":"eq"}
bridge TrustAnnotations.Test.Bridge.double_bridge {"goal":"TrustAnnotations.Test.Bridge.From0.goal.TrustAnnotations.Test.Bridge.double"}
-/
#guard_msgs in
#eval show MetaM _ from do
  let es := (entries (← getEnv)).filter fun e => e.attr == `bridge_goal || e.attr == `bridge
  logInfo m!"{"\n".intercalate (es.toList.map fun e => s!"{e.attr} {e.decl} {e.payload}")}"

/--
error: `@[bridge]` belongs on a theorem whose type is a bridge goal, but `TrustAnnotations.Test.Bridge.notABridge` states
  2 = 2
-/
#guard_msgs in
@[bridge] theorem notABridge : 2 = 2 := rfl

/--
error: `@[bridge_refuted]` belongs on a theorem whose type is the negation of a bridge goal, but `TrustAnnotations.Test.Bridge.notARefutation` states
  ¬double 1 = 3
-/
#guard_msgs in
@[bridge_refuted] theorem notARefutation : ¬ (double 1 = 3) := by decide

def triple (a n : Nat) : Nat := a * n

/--
warning: no goal for TrustAnnotations.Test.Bridge.triple: its old and new versions have different types:
  function expected
    From1.OLD.TrustAnnotations.Test.Bridge.triple a n
-/
#guard_msgs in
bridge_import "TrustAnnotations/Test/bridge-cone-signature.json"

/-- info: old copy true, goal false -/
#guard_msgs in
#eval show MetaM _ from do
  let env ← getEnv
  let old := env.contains `TrustAnnotations.Test.Bridge.From1.OLD.TrustAnnotations.Test.Bridge.triple
  let goal := env.contains `TrustAnnotations.Test.Bridge.From1.goal.TrustAnnotations.Test.Bridge.triple
  logInfo m!"old copy {old}, goal {goal}"

end TrustAnnotations.Test.Bridge
