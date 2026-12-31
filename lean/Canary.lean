import Absolute

namespace Diamond.Canary
open Stage Node Gap.Unbounded.Op

-- Corruptions of the certificate, not weakened conclusions about Exec.
private def truncate (r : Row) : Row :=
  if r.n = tip s2 then {r with last := r.birth, cut := r.birth, dst := r.src} else r
private def alias (r : Row) : Row :=
  if r.n = tip s0 then {r with dst := r.src} else r
private def duplicate (r : Row) : Row :=
  if r.n = core s1 H then {r with birth := 0} else r

theorem onePageShort : accepted plan105 104 6 4608 = false := by decide +kernel
theorem oneByteShort : accepted plan105 105 6 4607 = false := by decide +kernel
theorem mixMinima : accepted plan105 105 4 4608 = false := by decide +kernel
theorem missedRead : verified (plan105.map truncate) 105 = false := by decide +kernel
theorem copyOnSource : verified (plan105.map alias) 105 = false := by decide +kernel
theorem twoBirths : ¬ Serial (plan105.map duplicate) := by decide +kernel

-- The destination starts at the cut, not at cut+1. It overlaps q only
-- at that tick; comparing primary addresses at each tick would miss this.
private def r : Row := ⟨tip s0,1,7,0,4,1⟩
private def q : Row := ⟨tip s1,2,4,1,4,1⟩
theorem transientOnly : r.checkPair q = false ∧ r.checkPair {q with last := 3, cut := 3} = true := by
  decide +kernel

end Diamond.Canary
#print axioms Diamond.Canary.onePageShort
#print axioms Diamond.Canary.oneByteShort
#print axioms Diamond.Canary.mixMinima
#print axioms Diamond.Canary.missedRead
#print axioms Diamond.Canary.copyOnSource
#print axioms Diamond.Canary.twoBirths
#print axioms Diamond.Canary.transientOnly
