import Ports

namespace River
open Diamond

theorem ready110 : Ready (plan110.map prepare) := by decide +kernel
theorem ready111 : Ready (plan111.map prepare) := by decide +kernel
theorem ready115 : Ready (plan115.map prepare) := by decide +kernel
theorem ready116 : Ready (plan116.map prepare) := by decide +kernel
theorem ready120 : Ready (plan120.map prepare) := by decide +kernel

theorem pass96 : accepted (plan96.map prepare) 96 4 5760 = true := by decide +kernel
theorem pass105 : accepted (plan105.map prepare) 105 6 4608 = true := by decide +kernel
theorem pass106 : accepted (plan106.map prepare) 106 5 4544 = true := by decide +kernel
theorem pass107 : accepted (plan107.map prepare) 107 4 4480 = true := by decide +kernel
theorem pass108 : accepted (plan108.map prepare) 108 3 4416 = true := by decide +kernel

end River
#print axioms River.ready110
#print axioms River.ready111
#print axioms River.ready115
#print axioms River.ready116
#print axioms River.ready120
#print axioms River.pass96
#print axioms River.pass105
#print axioms River.pass106
#print axioms River.pass107
#print axioms River.pass108
