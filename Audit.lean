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

/-- info: 'GrapheneLowTemp.spinSusceptibility_semimetal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.spinSusceptibility_semimetal

/-- info: 'GrapheneLowTemp.spinSusceptibility_merging' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.spinSusceptibility_merging

/-- info: 'GrapheneLowTemp.ratio_semimetal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.ratio_semimetal

/-- info: 'GrapheneLowTemp.ratio_merging' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.ratio_merging

/-- info: 'GrapheneLowTemp.ratio_gapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.ratio_gapped

/-- info: 'GrapheneLowTemp.crystalSpecificHeat_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.crystalSpecificHeat_tendsto

/-- info: 'GrapheneLowTemp.crystalEnergy_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.crystalEnergy_tendsto

/-- info: 'GrapheneLowTemp.crystalHamiltonian_charpoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.crystalHamiltonian_charpoly

/-- info: 'GrapheneLowTemp.semimetal_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.semimetal_average

/-- info: 'GrapheneLowTemp.merging_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.merging_average

/-- info: 'GrapheneLowTemp.spinSusceptibility_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.spinSusceptibility_eq

/-- info: 'GrapheneLowTemp.dopedSpecificHeat_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.dopedSpecificHeat_linear

/-- info: 'GrapheneLowTemp.doping_coefficient_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.doping_coefficient_small

/-- info: 'GrapheneLowTemp.integral_cell_eq_valueSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.integral_cell_eq_valueSet

/-- info: 'GrapheneLowTemp.dopedSpecificHeat_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.dopedSpecificHeat_neg

/-- info: 'GrapheneLowTemp.dopedSpecificHeat_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.dopedSpecificHeat_zero

/-- info: 'GrapheneLowTemp.Pattern.inverse_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.Pattern.inverse_mass_le

/-- info: 'GrapheneLowTemp.Pattern.edge_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.Pattern.edge_growth

/-- info: 'GrapheneLowTemp.Pattern.act_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.Pattern.act_flip

/-- info: 'GrapheneLowTemp.holeyPattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GrapheneLowTemp.holeyPattern
