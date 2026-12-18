import Erdos176CertKit

/-!
# LowerBoundCerts.lean — Pure-Core Lean 4.37.0 Lower-Bound Witness Certificates

Author: Keven Crick
Pure Lean 4.37.0 kernel reduction (`Init` + `Erdos176CertKit` only; zero Mathlib,
zero `sorry`, zero `native_decide`, zero `ofReduceBool`, standard axioms only).
Each theorem proves `¬ ForcesDiscrepancyInt k l N` (equivalently `N(k, l) ≥ N + 1`)
from an explicit bit-packed avoiding coloring of `{1, ..., N}`.
-/

namespace Erdos176LowerBounds
open DiscrepancyCertCore

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def bitAt (w i : Nat) : Nat := (w >>> (i - 1)) % 2
def bitSign (w i : Nat) : Int := 2 * (bitAt w i : Int) - 1

theorem isSign_bitSign (w : Nat) : IsSign (bitSign w) := by
  intro n _
  have h : bitAt w n < 2 := Nat.mod_lt _ (by decide)
  unfold bitSign
  omega

def onesAP (w a d : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => onesAP w a d k + bitAt w (a + k * d)

theorem apSum_bitSign (w a d k : Nat) :
    apSum (bitSign w) a d k = 2 * (onesAP w a d k : Int) - k := by
  induction k with
  | zero => simp [apSum, onesAP]
  | succ k ih =>
    rw [apSum, onesAP, ih, bitSign]
    omega

def checkOneAP (w a d k l : Nat) : Bool :=
  let j := onesAP w a d k
  decide (k < 2 * j + l) && decide (2 * j < k + l)

def checkStride (w N k l d : Nat) : Bool :=
  allBelow (fun a => checkOneAP w (a + 1) d k l) (N - (k - 1) * d)

def checkStrideRange (w N k l d0 count : Nat) : Bool :=
  allBelow (fun i => checkStride w N k l (d0 + i)) count

theorem checkStride_sound (w N k l d : Nat) (hc : checkStride w N k l d = true) :
    ∀ a, 1 ≤ a → a + (k - 1) * d ≤ N →
      iabs (apSum (bitSign w) a d k) < l := by
  intro a ha he
  unfold checkStride at hc
  have g := allBelow_sound _ _ hc (a - 1) (by omega)
  rw [Nat.sub_add_cancel ha] at g
  unfold checkOneAP at g
  dsimp only at g
  have e := bool_and_eq_true g
  have hl : k < 2 * onesAP w a d k + l := decide_eq_true_iff.mp e.1
  have hu : 2 * onesAP w a d k < k + l := decide_eq_true_iff.mp e.2
  rw [apSum_bitSign, iabs_lt_iff]
  omega

theorem checkStrideRange_sound (w N k l d0 count : Nat)
    (hc : checkStrideRange w N k l d0 count = true) :
    ∀ d, d0 ≤ d → d < d0 + count →
      ∀ a, 1 ≤ a → a + (k - 1) * d ≤ N →
        iabs (apSum (bitSign w) a d k) < l := by
  intro d hlo hhi
  unfold checkStrideRange at hc
  have h := allBelow_sound _ _ hc (d - d0) (by omega)
  have hd : d0 + (d - d0) = d := by omega
  rw [hd] at h
  exact checkStride_sound w N k l d h

theorem not_forces_of_range (w N k l maxD : Nat)
    (hmax : ∀ d, 1 ≤ d → 1 + (k - 1) * d ≤ N → d < 1 + maxD)
    (hc : checkStrideRange w N k l 1 maxD = true) :
    ¬ ForcesDiscrepancyInt k l N := by
  rw [forcesDiscrepancyInt_iff_no_avoidsAP]
  intro hno
  apply hno (bitSign w) (fun n h1 _ => isSign_bitSign w n h1)
  intro a d ha hd he
  have hlt : d < 1 + maxD := hmax d hd (by omega)
  exact checkStrideRange_sound w N k l 1 maxD hc d hd hlt a ha he

theorem witness_N_17_2_ge_274 : ¬ ForcesDiscrepancyInt 17 2 273 :=
  not_forces_of_range 29527208030235098789757959560085595378368119997679363715408529139033953672233471 273 17 2 17 (by intro d _ _; omega) (by rfl)
#print axioms witness_N_17_2_ge_274

theorem witness_N_10_4_ge_102 : ¬ ForcesDiscrepancyInt 10 4 101 :=
  not_forces_of_range 1828101797222381153580299749201 101 10 4 11 (by intro d _ _; omega) (by rfl)
#print axioms witness_N_10_4_ge_102

theorem witness_N_12_4_ge_145 : ¬ ForcesDiscrepancyInt 12 4 144 :=
  not_forces_of_range 7703571868914548127793987268393053727184411 144 12 4 13 (by intro d _ _; omega) (by rfl)
#print axioms witness_N_12_4_ge_145

theorem witness_N_9_5_ge_154 : ¬ ForcesDiscrepancyInt 9 5 153 :=
  not_forces_of_range 7880377529642713260373184411644732775622445811 153 9 5 19 (by intro d _ _; omega) (by rfl)
#print axioms witness_N_9_5_ge_154

theorem witness_N_7_5_ge_176 : ¬ ForcesDiscrepancyInt 7 5 175 :=
  not_forces_of_range 38774037470942729027219349531014424822484239729631987 175 7 5 29 (by intro d _ _; omega) (by rfl)
#print axioms witness_N_7_5_ge_176

theorem witness_N_14_4_ge_209 : ¬ ForcesDiscrepancyInt 14 4 208 :=
  not_forces_of_range 1600685367043974749177985586145282592395657456842003758121215 208 14 4 15 (by intro d _ _; omega) (by rfl)
#print axioms witness_N_14_4_ge_209

theorem witness_N_10_6_ge_190 : ¬ ForcesDiscrepancyInt 10 6 189 :=
  not_forces_of_range 254597541604907869026492021253770569880454169161724748319 189 10 6 20 (by intro d _ _; omega) (by rfl)
#print axioms witness_N_10_6_ge_190

theorem witness_N_11_5_ge_172 : ¬ ForcesDiscrepancyInt 11 5 171 :=
  not_forces_of_range 2721576590391182564787669879862254632402506906182423 171 11 5 17 (by intro d _ _; omega) (by rfl)
#print axioms witness_N_11_5_ge_172

def w_8_6_974 : Nat := 30355351141614766836498275906924864531353159260554658071922450677680299047690494712545881064577008862625636088737432599366119964461835286200968451779315082447399400045029158714393487977554297674386474017007904142332878737807487802864547840875256152308963697751168749998502173904847895193004787
private theorem chk_8_6_c0 : checkStrideRange w_8_6_974 974 8 6 1 10 = true := by rfl
private theorem chk_8_6_c1 : checkStrideRange w_8_6_974 974 8 6 11 10 = true := by rfl
private theorem chk_8_6_c2 : checkStrideRange w_8_6_974 974 8 6 21 15 = true := by rfl
private theorem chk_8_6_c3 : checkStrideRange w_8_6_974 974 8 6 36 20 = true := by rfl
private theorem chk_8_6_c4 : checkStrideRange w_8_6_974 974 8 6 56 25 = true := by rfl
private theorem chk_8_6_c5 : checkStrideRange w_8_6_974 974 8 6 81 30 = true := by rfl
private theorem chk_8_6_c6 : checkStrideRange w_8_6_974 974 8 6 111 29 = true := by rfl
theorem witness_N_8_6_ge_975 : ¬ ForcesDiscrepancyInt 8 6 974 := by
  rw [forcesDiscrepancyInt_iff_no_avoidsAP]
  intro hno
  apply hno (bitSign w_8_6_974) (fun n h1 _ => isSign_bitSign w_8_6_974 n h1)
  intro a d ha hd he
  have hle : d ≤ 139 := by omega
  by_cases h0 : d < 11
  · exact checkStrideRange_sound w_8_6_974 974 8 6 1 10 chk_8_6_c0 d (by omega) h0 a ha he
  by_cases h1 : d < 21
  · exact checkStrideRange_sound w_8_6_974 974 8 6 11 10 chk_8_6_c1 d (by omega) h1 a ha he
  by_cases h2 : d < 36
  · exact checkStrideRange_sound w_8_6_974 974 8 6 21 15 chk_8_6_c2 d (by omega) h2 a ha he
  by_cases h3 : d < 56
  · exact checkStrideRange_sound w_8_6_974 974 8 6 36 20 chk_8_6_c3 d (by omega) h3 a ha he
  by_cases h4 : d < 81
  · exact checkStrideRange_sound w_8_6_974 974 8 6 56 25 chk_8_6_c4 d (by omega) h4 a ha he
  by_cases h5 : d < 111
  · exact checkStrideRange_sound w_8_6_974 974 8 6 81 30 chk_8_6_c5 d (by omega) h5 a ha he
  exact checkStrideRange_sound w_8_6_974 974 8 6 111 29 chk_8_6_c6 d (by omega) (by omega) a ha he
#print axioms witness_N_8_6_ge_975

theorem witness_N_12_6_ge_255 : ¬ ForcesDiscrepancyInt 12 6 254 :=
  not_forces_of_range 588082347385416802684925006396816524560602152225455158769626043595939459935 254 12 6 23 (by intro d _ _; omega) (by rfl)
#print axioms witness_N_12_6_ge_255

end Erdos176LowerBounds
