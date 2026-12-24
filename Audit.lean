import GrapheneLowTemp

/-!
Fails to compile if a theorem listed here uses `sorry` or any axiom other than the three standard
ones. Run with `lake env lean Audit.lean`.
-/

/-- info: 'GrapheneLowTemp.specificHeat_semimetal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.specificHeat_semimetal

/-- info: 'GrapheneLowTemp.specificHeat_graphene' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.specificHeat_graphene

/-- info: 'GrapheneLowTemp.specificHeat_merging' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.specificHeat_merging

/-- info: 'GrapheneLowTemp.specificHeat_merging_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.specificHeat_merging_equal

/-- info: 'GrapheneLowTemp.specificHeat_gapped_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.specificHeat_gapped_le

/-- info: 'GrapheneLowTemp.specificHeat_gapped_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.specificHeat_gapped_log

/-- info: 'GrapheneLowTemp.coefficient_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.coefficient_minimal

/-- info: 'GrapheneLowTemp.hasDerivAt_energyPerCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.hasDerivAt_energyPerCell

/-- info: 'GrapheneLowTemp.blochHamiltonian_charpoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.blochHamiltonian_charpoly

/-- info: 'GrapheneLowTemp.fermi_add_fermi_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.fermi_add_fermi_neg

/-- info: 'GrapheneLowTemp.specificHeat_swap₁₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.specificHeat_swap₁₂

/-- info: 'GrapheneLowTemp.specificHeat_swap₁₃' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.specificHeat_swap₁₃

/-- info: 'GrapheneLowTemp.zetaSum_eq_riemannZeta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.zetaSum_eq_riemannZeta
