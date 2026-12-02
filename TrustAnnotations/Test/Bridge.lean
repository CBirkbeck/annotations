module

public import TrustAnnotations
meta import TrustAnnotations

@[expose] public section

/-!
# Tests for bridges

`bridge-cone.json` holds, by hand, the old version of `double` below: `fun n => n + n`, where the
current one is `2 * n`. `bridge_import` rebuilds it as `From0.OLD.…double`, with a goal
`From0.goal.…double`; a theorem proving the goal is a bridge, and the attributes refuse a theorem
that does not state it.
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

/-! Declarations above `double`, written the same in both versions: their old versions are rebuilt by
substitution (`bridge-rebuild.json`). `posDouble` holds a proof of `double_pos`, a theorem with a goal,
so it is rebuilt once the bridge of `double_pos` gives `double_pos` an old copy: `bridge_rebuild` runs
again after `bridge_complete`. `triple` rests on nothing that changed, and gets no goal. -/

def quad (n : Nat) : Nat := double n + double n

theorem double_pos (n : Nat) (h : 0 < n) : 0 < double n := by unfold double; omega

def posDouble (n : Nat) (h : 0 < n) : {m : Nat // 0 < m} := ⟨double n, double_pos n h⟩

def triple (n : Nat) : Nat := 3 * n

/-- `useDS` rests on `doubleSucc`, which no record names: `doubleSucc` gets a helper goal, proved first. -/
def doubleSucc (n : Nat) : Nat := double n + 1

def useDS (n : Nat) : Nat := doubleSucc n * 2

/-- An inductive type above `double`: its old copy is an inductive type too, with its constructor's
type substituted. -/
structure DoubleBig (n : Nat) : Prop where
  big : 10 ≤ double n

/--
warning: no goal for TrustAnnotations.Test.Bridge.posDouble: rests on TrustAnnotations.Test.Bridge.double_pos, which has no old copy (a theorem with a goal: its old copy comes from its bridge, by bridge_complete)
---
warning: no goal for TrustAnnotations.Test.Bridge.triple: nothing it rests on has an old copy here
---
info: rebuilt 4 old versions, 1 could not be
-/
#guard_msgs in
bridge_rebuild "TrustAnnotations/Test/bridge-rebuild.json"

/-- info: [("TrustAnnotations.Test.Bridge.doubleSucc", true), ("TrustAnnotations.Test.Bridge.useDS", false)] -/
#guard_msgs in
#eval show MetaM _ from do
  let es := (entries (← getEnv)).filter fun e => e.attr == `bridge_goal &&
    (`TrustAnnotations.Test.Bridge.Up.goal).isPrefixOf e.decl
  let rows := es.filterMap fun e => (Json.parse e.payload).toOption.bind fun p =>
    match p.getObjValAs? String "of", p.getObjValAs? Bool "helper" with
    | .ok of, .ok h => if of.endsWith "DS" || of.endsWith "Succ" then some (of, h) else none
    | _, _ => none
  return rows.toList

/--
info: def TrustAnnotations.Test.Bridge.Up.OLD.TrustAnnotations.Test.Bridge.quad : Nat → Nat :=
fun n => From0.OLD.TrustAnnotations.Test.Bridge.double n + From0.OLD.TrustAnnotations.Test.Bridge.double n
-/
#guard_msgs in
#print Up.OLD.TrustAnnotations.Test.Bridge.quad

@[bridge] theorem Up.bridge.quad :
    _root_.TrustAnnotations.Test.Bridge.Up.goal.TrustAnnotations.Test.Bridge.quad := by
  intro n
  unfold _root_.TrustAnnotations.Test.Bridge.Up.OLD.TrustAnnotations.Test.Bridge.quad
    _root_.TrustAnnotations.Test.Bridge.quad
  rw [double_bridge]

/-- A goal on a theorem equates the two statements. A bridge whose type is a goal is unfolded into its
equation before `simp` uses it. -/
@[bridge] theorem Up.bridge.double_pos :
    _root_.TrustAnnotations.Test.Bridge.Up.goal.TrustAnnotations.Test.Bridge.double_pos := by
  delta _root_.TrustAnnotations.Test.Bridge.Up.goal.TrustAnnotations.Test.Bridge.double_pos
  have h := double_bridge
  unfold _root_.TrustAnnotations.Test.Bridge.From0.goal.TrustAnnotations.Test.Bridge.double at h
  simp only [h]

/-- A goal on a `Prop` structure: each way, take it apart, rewrite with the lower bridges, put it
together. -/
@[bridge] theorem Up.bridge.DoubleBig :
    _root_.TrustAnnotations.Test.Bridge.Up.goal.TrustAnnotations.Test.Bridge.DoubleBig := by
  intro n
  have h := double_bridge
  unfold _root_.TrustAnnotations.Test.Bridge.From0.goal.TrustAnnotations.Test.Bridge.double at h
  apply propext
  constructor <;> intro hb <;> cases hb <;> constructor <;> simp only [h] at * <;> assumption

/-- info: added 4 equations -/
#guard_msgs in
bridge_equations TrustAnnotations.Test.Bridge.Up using TrustAnnotations.Test.Bridge.From0

/-- With the bridges as equations, `simp` rewrites with them; the helper goal comes first. -/
@[bridge] theorem Up.bridge.doubleSucc :
    _root_.TrustAnnotations.Test.Bridge.Up.goal.TrustAnnotations.Test.Bridge.doubleSucc := by
  intro n
  unfold _root_.TrustAnnotations.Test.Bridge.Up.OLD.TrustAnnotations.Test.Bridge.doubleSucc
    _root_.TrustAnnotations.Test.Bridge.doubleSucc
  simp only [Up.eq.TrustAnnotations.Test.Bridge.double]

/-- info: added 1 equations -/
#guard_msgs in
bridge_equations TrustAnnotations.Test.Bridge.Up using TrustAnnotations.Test.Bridge.From0

@[bridge] theorem Up.bridge.useDS :
    _root_.TrustAnnotations.Test.Bridge.Up.goal.TrustAnnotations.Test.Bridge.useDS := by
  intro n
  unfold _root_.TrustAnnotations.Test.Bridge.Up.OLD.TrustAnnotations.Test.Bridge.useDS
    _root_.TrustAnnotations.Test.Bridge.useDS
  simp only [Up.eq.TrustAnnotations.Test.Bridge.doubleSucc]

/-- info: added 1 old theorems -/
#guard_msgs in
bridge_complete TrustAnnotations.Test.Bridge.Up

/--
info: TrustAnnotations.Test.Bridge.Up.OLD.TrustAnnotations.Test.Bridge.double_pos (n : Nat) (h : 0 < n) :
  0 < From0.OLD.TrustAnnotations.Test.Bridge.double n
-/
#guard_msgs in
#check Up.OLD.TrustAnnotations.Test.Bridge.double_pos

/--
warning: no goal for TrustAnnotations.Test.Bridge.triple: nothing it rests on has an old copy here
---
info: rebuilt 1 old versions, 0 could not be
-/
#guard_msgs in
bridge_rebuild "TrustAnnotations/Test/bridge-rebuild.json"

/--
info: def TrustAnnotations.Test.Bridge.Up.OLD.TrustAnnotations.Test.Bridge.posDouble : (n : Nat) → 0 < n → { m // 0 < m } :=
fun n h => ⟨From0.OLD.TrustAnnotations.Test.Bridge.double n, Up.OLD.TrustAnnotations.Test.Bridge.double_pos n h⟩
-/
#guard_msgs in
set_option pp.proofs true in
#print Up.OLD.TrustAnnotations.Test.Bridge.posDouble

end TrustAnnotations.Test.Bridge
