module

public import ConjectureLab.CollatzCoalescenceScan

/-!
# Certified minimum weights and multiplicities for short intervals
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

open Finset

theorem table2 : seedList 1 1 3 = [4] := by
  rw [leaves_eq]
  decide +kernel

theorem cut2 : Cut 1 3 1 := cut_of_list table2 (by decide +kernel)

theorem seeds2 : seeds 1 3 1 = {4} := by rw [seedList_eq,table2]; simp

theorem table3 : seedList 2 2 6 = [4] := by
  rw [leaves_eq]
  decide +kernel

theorem cut3 : Cut 2 6 2 := cut_of_list table3 (by decide +kernel)

theorem seeds3 : seeds 2 6 2 = {4} := by rw [seedList_eq,table3]; simp

theorem table4 : seedList 3 3 9 = [354,355] := by
  rw [leaves_eq]
  decide +kernel

theorem cut4 : Cut 3 9 3 := cut_of_list table4 (by decide +kernel)

theorem seeds4 : seeds 3 9 3 = {354,355} := by rw [seedList_eq,table4]; simp

theorem table5 : seedList 4 3 9 = [354] := by
  rw [leaves_eq]
  decide +kernel

theorem cut5 : Cut 4 9 3 := cut_of_list table5 (by decide +kernel)

theorem seeds5 : seeds 4 9 3 = {354} := by rw [seedList_eq,table5]; simp

theorem table6 : seedList 5 4 12 = [944] := by
  rw [leaves_eq]
  decide +kernel

theorem cut6 : Cut 5 12 4 := cut_of_list table6 (by decide +kernel)

theorem seeds6 : seeds 5 12 4 = {944} := by rw [seedList_eq,table6]; simp

theorem table7 : seedList 6 5 15 = [28564] := by
  rw [leaves_eq]
  decide +kernel

theorem cut7 : Cut 6 15 5 := cut_of_list table7 (by decide +kernel)

theorem seeds7 : seeds 6 15 5 = {28564} := by rw [seedList_eq,table7]; simp

end ConjectureLab.Collatz.Coalescence
