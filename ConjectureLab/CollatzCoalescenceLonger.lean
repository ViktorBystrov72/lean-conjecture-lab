module

public import ConjectureLab.CollatzCoalescenceTables
public import ConjectureLab.CollatzCoalescenceScan

/-!
# Certified prefixes for eight through twelve consecutive starts
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

open Finset

theorem table8 : seedList 7 6 24 =
    [3475088,3221904,1403824,12795760,3221906,3475089,3221905,1403825,3221907] := by
  rw [leaves_eq]
  decide +kernel

theorem cut8 : Cut 7 24 6 := cut_of_list table8 (by decide +kernel)

theorem seeds8 : seeds 7 24 6 =
    {3475088,3221904,1403824,12795760,3221906,3475089,3221905,1403825,3221907} := by
  rw [seedList_eq,table8]
  simp

theorem table9 : seedList 8 6 18 = [67216,76176,93104,76178,76177] := by
  rw [leaves_eq]
  decide +kernel

theorem cut9 : Cut 8 18 6 := cut_of_list table9 (by decide +kernel)

theorem seeds9 : seeds 8 18 6 = {67216,76176,93104,76178,76177} := by rw [seedList_eq,table9]; simp

theorem table10 : seedList 9 6 18 = [76176,76177] := by
  rw [leaves_eq]
  decide +kernel

theorem cut10 : Cut 9 18 6 := cut_of_list table10 (by decide +kernel)

theorem seeds10 : seeds 9 18 6 = {76176,76177} := by rw [seedList_eq,table10]; simp

theorem table11 : seedList 10 6 17 = [76176] := by
  rw [leaves_eq]
  decide +kernel

theorem cut11 : Cut 10 17 6 := cut_of_list table11 (by decide +kernel)

theorem seeds11 : seeds 10 17 6 = {76176} := by rw [seedList_eq,table11]; simp

theorem table12 : seedList 11 7 19 = [400304,315178] := by
  rw [leaves_eq]
  decide +kernel

theorem cut12 : Cut 11 19 7 := cut_of_list table12 (by decide +kernel)

theorem seeds12 : seeds 11 19 7 = {400304,315178} := by rw [seedList_eq,table12]; simp

end ConjectureLab.Collatz.Coalescence
