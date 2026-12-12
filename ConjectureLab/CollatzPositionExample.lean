module

public import ConjectureLab.CollatzPositionIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The two-position clock at six extra ternary digits

The exponent circle has length 4374 modulo 6561. The certificate
gives 37 intervals covering the circle and 197 left endpoints
that all avoid residue 997 when one unit of time is removed.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Positions
open Finset

noncomputable section

open Partners Frontier Savings

private def spans : List (ℕ × ℕ) :=
  [(61,1),(133,127),(32,180),(1,301),(31,475),(64,638),(10,746),(73,913),
    (39,1029),(54,1144),(23,1253),(94,1388),(78,1474),(3,1533),(47,1673),(35,1787),
    (8,1902),(22,2018),(5,2153),(14,2322),(86,2502),(9,2583),(62,2766),(12,2794),
    (36,2962),(15,2985),(141,3165),(7,3187),(27,3303),(51,3453),(37,3523),(17,3659),
    (59,3827),(20,3876),(43,3979),(2,4074),(21,4197)]

private def starts : List ℕ :=
  [301,4074,1533,2540,2153,970,3187,1902,2583,746,1529,2794,565,2322,2985,2516,
    3659,1864,2641,3876,4197,2018,1253,1096,2125,732,3303,2168,143,3406,475,180,
    1761,1508,1787,2962,3523,762,1029,2954,3269,2680,3979,1020,2565,674,1673,1102,
    3301,3870,3453,1958,2831,1144,2947,3480,777,974,3827,1348,1,2766,369,638,
    1745,256,295,270,3687,3866,2417,784,913,3282,3441,452,2927,1474,3313,1596,
    1089,2060,359,868,205,2502,2463,2858,545,1882,1795,168,273,1388,569,3058,
    793,1884,351,566,1889,2938,3031,1818,4155,3308,1589,64,1219,2886,21,3782,
    1127,1726,1189,3630,2529,530,1961,2092,25,2592,15,842,1175,4078,3559,2688,
    2685,3260,227,1852,127,2460,3249,1952,575,2704,4309,450,3165,4208,3677,802,
    67,3948,3891,4196,2243,3436,1981,2748,2511,458,2105,400,2761,4140,483,284,
    347,3358,3865,2292,3639,2216,2801,2104,2377,120,315,422,2177,3928,4129,540,
    717,2192,4307,2998,1831,2094,1929,1694,1901,2230,1315,3324,1035,1844,791,166,
    4039,2772,3867,1184,2435]

theorem cover_199 : Cover 6 2 199 := by
  apply chain_cover (w := 997) (L := spans) (by decide)
  decide +kernel

set_option maxRecDepth 8192 in
theorem miss_198 :
    ¬∃ x, Pattern 198 2 x ∧ x ≡ 997 [MOD 3^8] := by
  apply away_miss (a := 6) (L := starts) (by decide)
  decide +kernel

theorem clock_six_two : clock 6 2 = 199 := by
  have le := (clock_le (by decide : 0 < 2)).mpr cover_199
  have bad : ¬clock 6 2 ≤ 198 :=
    fun h => miss_198 ((clock_le (by decide)).mp h 997 (by decide))
  omega

end
end Positions
end ConjectureLab.Collatz
