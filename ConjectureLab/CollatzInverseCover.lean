module

public import ConjectureLab.CollatzInverseLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An adaptive inverse path certificate

The targets are units modulo three. Read one more ternary digit for
each available odd step. A leaf stores a witness using at most 5/2
shortcut steps per odd step. A fork also stores a witness in case the
odd budget ends at that node, with three extra shortcut steps allowed.
All 411 witnesses include an affine error bound and lift to entire
ternary classes.
-/


@[expose] public section
namespace ConjectureLab.Collatz
namespace Partners
open Finset

namespace Cover

/-- A block that either uses the whole remaining budget d, or leaves
room to apply the construction recursively at its starting unit z. -/
def Short (d v : ℕ) : Prop :=
  ∃ j e z : ℕ, 0 < j ∧ j ≤ d ∧ e ≤ 5*j/2+3 ∧ (j < d → e ≤ 5*j/2) ∧
    ¬3 ∣ z ∧ Path e j z v ∧ 2*(2^e*v) ≤ 2*(3^j*z)+2^e

private inductive Table where
  | tip (z : ℕ)
  | fork (z : ℕ) (a b c : Table)

private def test (j e r z : ℕ) : Bool :=
  z % 3 != 0 && orbit shortcut e z == r && oddSteps e z == j &&
    decide (2*(2^e*r) ≤ 2*(3^j*z)+2^e)

private def check : Table → ℕ → ℕ → Bool
  | .tip z, j, r => test j (5*j/2) r z
  | .fork z a b c, j, r =>
    test j (5*j/2+3) r z &&
    check a (j+1) r &&
    check b (j+1) (r + 3^(j+1)) &&
    check c (j+1) (r + 2*3^(j+1))

private theorem lift {d j e r z : ℕ} (pos : 0 < j) (le : j ≤ d)
    (budget : e ≤ 5*j/2+3) (more : j < d → e ≤ 5*j/2)
    (good : test j e r z = true) (q : ℕ) : Short d (r + 3^(j+1)*q) := by
  simp only [test,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at good
  obtain ⟨⟨⟨u,h⟩,a⟩,loss⟩ := good
  refine ⟨j,e,2^e*(3*q)+z,pos,le,budget,more,?_,⟨?_,?_⟩,?_⟩
  · rw [mul_left_comm (2^e) 3]
    omega
  · rw [orbit_shortcut_affine,a,h]
    ring
  · rw [oddSteps_affine,a]
  · rw [pow_succ 3 j]
    linarith only [loss]

private theorem descend (S : Table) {d j r : ℕ} (pos : 0 < j) (le : j ≤ d)
    (good : check S j r = true) (q : ℕ) : Short d (r + 3^(j+1)*q) := by
  induction S generalizing j r q with
  | tip z => exact lift (e := 5*j/2) (z := z) pos le (by omega) (by omega) good q
  | fork z a b c ia ib ic =>
    simp only [check,Bool.and_eq_true] at good
    obtain ⟨⟨⟨h,A⟩,B⟩,C⟩ := good
    rcases le.eq_or_lt with eq | lt
    · exact lift (e := 5*j/2+3) pos le (by omega) (by omega) h q
    have v := Nat.div_add_mod q 3
    rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with w | w | w
    · rw [show r + 3^(j+1)*q = r + 3^(j+1+1)*(q/3) by
        rw [pow_succ 3 (j+1),mul_assoc,show 3*(q/3) = q by omega]]
      exact ia (by omega) lt A _
    · rw [show r + 3^(j+1)*q = r + 3^(j+1) + 3^(j+1+1)*(q/3) by
        rw [pow_succ 3 (j+1),mul_assoc,show q = 3*(q/3)+1 by omega]
        rw [show (3*(q/3)+1)/3=q/3 by omega]
        ring]
      exact ib (by omega) lt B _
    · rw [show r + 3^(j+1)*q = r + 2*3^(j+1) + 3^(j+1+1)*(q/3) by
        rw [pow_succ 3 (j+1),mul_assoc,show q = 3*(q/3)+2 by omega]
        rw [show (3*(q/3)+2)/3=q/3 by omega]
        ring]
      exact ic (by omega) lt C _

private def tab1 : Table :=
  (.tip 1)

set_option maxHeartbeats 2500000 in
private theorem good1 : check tab1 1 1 = true := by decide +kernel

private def tab4 : Table :=
  (.tip 5)

set_option maxHeartbeats 2500000 in
private theorem good4 : check tab4 1 4 = true := by decide +kernel

private def tab7 : Table :=
  (.fork 74
    (.fork 197
      (.fork 262 (.tip 86) (.tip 1111) (.tip 2135))
      (.fork 1286
        (.fork 3430
          (.tip 571)
          (.tip 4667)
          (.fork 70109
            (.tip 23369)
            (.tip 56137)
            (.fork 711275
              (.fork 948367 (.tip 316105) (.tip 1364683) (.tip 2413259))
              (.tip 249611)
              (.tip 380683))))
        (.fork 11621
          (.fork 15494
            (.fork 41345
              (.fork 55127 (.tip 18361) (.tip 1066951) (.tip 2115527))
              (.fork 1103702 (.tip 367886) (.tip 1416463) (.tip 2465039))
              (.fork 2152279
                (.tip 717409)
                (.tip 1765985)
                (.fork 22516651 (.tip 3752747) (.tip 7947055) (.tip 12141359))))
            (.tip 37931)
            (.tip 70699))
          (.fork 48262 (.tip 16087) (.tip 48854) (.tip 81623))
          (.fork 81029
            (.fork 216107
              (.tip 36011)
              (.tip 167083)
              (.fork 2385295 (.tip 795083) (.tip 1843657) (.tip 2892235)))
            (.tip 59777)
            (.tip 92545)))
        (.fork 19814
          (.fork 26419
            (.fork 70478
              (.fork 93971 (.tip 31310) (.tip 1079899) (.tip 2128475))
              (.tip 142811)
              (.tip 273883))
            (.fork 332623
              (.fork 443497 (.tip 147817) (.tip 1196395) (.tip 2244971))
              (.tip 186503)
              (.tip 317575))
            (.fork 594767
              (.fork 793022
                (.fork 2114726
                  (.tip 352427)
                  (.fork 36374066 (.tip 12124687) (.tip 45679118) (.tip 79233551))
                  (.tip 8741035))
                (.tip 1312903)
                (.tip 2361479))
              (.fork 1841597 (.tip 613865) (.tip 1662439) (.tip 2711017))
              (.fork 2890174 (.tip 963391) (.tip 2011967) (.tip 3060542))))
          (.fork 59195 (.tip 19727) (.tip 52495) (.tip 85262))
          (.fork 91963 (.tip 30649) (.tip 63419) (.tip 96187))))
      (.fork 2309
        (.tip 769)
        (.tip 1793)
        (.fork 22550
          (.fork 30067
            (.fork 80179
              (.tip 13355)
              (.tip 144427)
              (.fork 2204057 (.tip 734665) (.tip 1783243) (.tip 2831819)))
            (.tip 42785)
            (.tip 75553))
          (.fork 62834
            (.tip 20939)
            (.tip 53707)
            (.fork 691846
              (.tip 115307)
              (.tip 246379)
              (.fork 3019613 (.tip 1006537) (.tip 2055113) (.tip 3103675))))
          (.fork 95603 (.tip 31867) (.tip 64631) (.tip 97403)))))
    (.fork 454
      (.fork 605
        (.fork 1613
          (.fork 2150 (.tip 715) (.tip 33481) (.tip 66251))
          (.tip 4363)
          (.tip 8459))
        (.tip 1225)
        (.tip 2249))
      (.tip 203)
      (.tip 331))
    (.fork 710
      (.fork 947
        (.fork 2525
          (.fork 3365
            (.tip 1121)
            (.tip 33889)
            (.fork 533263
              (.fork 711035 (.tip 237001) (.tip 1285579) (.tip 2334155))
              (.tip 219947)
              (.tip 351019)))
          (.fork 36134
            (.tip 12043)
            (.fork 358502
              (.fork 478003 (.tip 159329) (.tip 1207903) (.tip 2256481))
              (.fork 1526579 (.tip 508859) (.tip 1557433) (.tip 2606011))
              (.fork 2575154 (.tip 858383) (.tip 1906958) (.tip 2955535)))
            (.tip 77579))
          (.fork 68902 (.tip 22967) (.tip 55735) (.tip 88502)))
        (.tip 1339)
        (.tip 2363))
      (.fork 1970
        (.fork 5254
          (.tip 875)
          (.fork 39773
            (.fork 106079
              (.tip 17675)
              (.tip 148747)
              (.fork 2238590 (.tip 746185) (.tip 1794763) (.tip 2843339)))
            (.tip 46025)
            (.tip 78793))
          (.tip 9067))
        (.fork 13445
          (.fork 17926 (.tip 5975) (.tip 38743) (.tip 71510))
          (.fork 50699
            (.tip 16897)
            (.fork 397342 (.tip 66223) (.tip 197291) (.tip 328367))
            (.tip 82433))
          (.fork 83467
            (.fork 222587
              (.fork 296783 (.tip 98927) (.tip 1147499) (.tip 2196079))
              (.fork 1345358 (.tip 448441) (.tip 1497019) (.tip 2545595))
              (.fork 2393935 (.tip 797966) (.tip 1846543) (.tip 2895119)))
            (.tip 60587)
            (.tip 93355)))
        (.fork 21638
          (.fork 28850 (.tip 9614) (.tip 42383) (.tip 75151))
          (.fork 61619 (.tip 20539) (.tip 53305) (.tip 86075))
          (.fork 94387
            (.fork 251707
              (.tip 41947)
              (.fork 1384174 (.tip 461390) (.tip 1509967) (.tip 2558543))
              (.tip 304091))
            (.fork 513851
              (.tip 85639)
              (.fork 1733711 (.tip 577903) (.tip 1626479) (.tip 2675051))
              (.tip 347783))
            (.fork 775987
              (.fork 1034663 (.tip 344879) (.tip 1393451) (.tip 2442031))
              (.fork 2083225
                (.fork 5555323
                  (.tip 925867)
                  (.tip 5120171)
                  (.fork 74515963 (.tip 24838625) (.tip 58393057) (.tip 91947479)))
                (.tip 1742983)
                (.tip 2791559))
              (.fork 3131815 (.tip 1043927) (.tip 2092507) (.tip 3141083))))))
      (.fork 2995
        (.fork 7987
          (.fork 10649
            (.tip 3547)
            (.fork 290542
              (.fork 387389 (.tip 129121) (.tip 1177705) (.tip 2226281))
              (.tip 179495)
              (.tip 310567))
            (.tip 69083))
          (.fork 43417
            (.tip 14471)
            (.tip 47239)
            (.fork 640067
              (.fork 853421 (.tip 284473) (.tip 1333049) (.tip 2381623))
              (.fork 1901998 (.tip 633998) (.tip 1682575) (.tip 2731151))
              (.fork 2950574
                (.tip 983521)
                (.tip 2032097)
                (.fork 24645419 (.tip 4107563) (.tip 8301863) (.tip 12496171)))))
          (.fork 76183
            (.fork 203161
              (.fork 270881
                (.tip 90283)
                (.tip 1138859)
                (.fork 17499566
                  (.tip 2916583)
                  (.tip 7110887)
                  (.fork 90441619 (.tip 30147193) (.tip 63701633) (.tip 97256065))))
              (.fork 1319453 (.tip 439817) (.tip 1488391) (.tip 2536969))
              (.fork 2368033 (.tip 789343) (.tip 1837919) (.tip 2886494)))
            (.fork 465305
              (.fork 620407 (.tip 206798) (.tip 1255375) (.tip 2303951))
              (.tip 208619)
              (.tip 339691))
            (.fork 727447
              (.fork 969931
                (.fork 2586487
                  (.fork 3448649 (.tip 1149547) (.tip 34703977) (.tip 68258411))
                  (.tip 4625383)
                  (.tip 8819687))
                (.tip 1371883)
                (.tip 2420459))
              (.fork 2018507 (.tip 672827) (.tip 1721401) (.tip 2769979))
              (.fork 3067081 (.tip 1022351) (.tip 2070926) (.tip 3119503)))))
        (.fork 16178
          (.tip 2695)
          (.tip 6791)
          (.fork 87107 (.tip 29035) (.tip 61801) (.tip 94571)))
        (.fork 24371
          (.fork 32494 (.tip 10831) (.tip 43598) (.tip 76367))
          (.fork 65261 (.tip 21751) (.tip 54521) (.tip 87289))
          (.fork 98030
            (.fork 261413
              (.fork 348551 (.tip 116183) (.tip 1164758) (.tip 2213335))
              (.fork 1397126 (.tip 465707) (.tip 1514273) (.tip 2562859))
              (.fork 2445703 (.tip 815233) (.tip 1863809) (.tip 2912375)))
            (.tip 65441)
            (.tip 98209))))))

set_option maxHeartbeats 2500000 in
private theorem good7 : check tab7 1 7 = true := by decide +kernel

private def tab2 : Table :=
  (.tip 2)

set_option maxHeartbeats 2500000 in
private theorem good2 : check tab2 1 2 = true := by decide +kernel

private def tab5 : Table :=
  (.fork 53
    (.tip 17)
    (.tip 49)
    (.fork 653
      (.fork 869
        (.tip 289)
        (.tip 1313)
        (.fork 18701
          (.tip 3115)
          (.tip 7211)
          (.fork 90470 (.tip 30155) (.tip 62923) (.tip 95689))))
      (.fork 1894 (.tip 631) (.tip 1655) (.tip 2678))
      (.fork 2918
        (.tip 971)
        (.fork 15974
          (.fork 21299 (.tip 7099) (.tip 39865) (.tip 72635))
          (.fork 54067
            (.tip 18017)
            (.tip 50785)
            (.fork 668467
              (.tip 111403)
              (.fork 1939865 (.tip 646619) (.tip 1695191) (.tip 2743771))
              (.tip 373547)))
          (.fork 86834 (.tip 28943) (.tip 61711) (.tip 94478)))
        (.tip 3019))))

set_option maxHeartbeats 2500000 in
private theorem good5 : check tab5 1 5 = true := by decide +kernel

private def tab8 : Table :=
  (.tip 10)

set_option maxHeartbeats 2500000 in
private theorem good8 : check tab8 1 8 = true := by decide +kernel


/-- No choice of high ternary digits is required. -/
theorem short {d v : ℕ} (pos : 0 < d) (u : ¬3 ∣ v) : Short d v := by
  have cases : v%9 = 1 ∨ v%9 = 2 ∨ v%9 = 4 ∨ v%9 = 5 ∨ v%9 = 7 ∨ v%9 = 8 := by
    omega
  have h : ∃ S : Table, check S 1 (v%9) = true := by
    rcases cases with h | h | h | h | h | h <;> rw [h]
    · exact ⟨_,good1⟩
    · exact ⟨_,good2⟩
    · exact ⟨_,good4⟩
    · exact ⟨_,good5⟩
    · exact ⟨_,good7⟩
    · exact ⟨_,good8⟩
  obtain ⟨S,hS⟩ := h
  have endpt := descend S (by decide : 0 < 1) pos hS (v/9)
  rwa [show 3^(1+1) = 9 by rfl,Nat.mod_add_div] at endpt

end Cover

end Partners
end ConjectureLab.Collatz
