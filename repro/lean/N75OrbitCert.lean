import Erdos176CertKit

/-!
# N75OrbitCert.lean — Pure-Core Lean 4.37.0 Soundness of the 14-Variable Even-Length
  Dihedral Center Orbit Partition (4,160 Canonical Cases) for `N(7, 5) = N(7, 4) = 176`

Author: Keven Crick
Pure Lean 4.37.0 core (`Init` + `Erdos176CertKit` only; zero Mathlib, zero `sorry`,
zero `admit`, zero custom axioms, zero `native_decide`, zero `ofReduceBool`).
-/

namespace N75OrbitCert
open DiscrepancyCertCore

/-- Bit `j` (`0 ≤ j < 6`) is `1` iff `g a = g pivot`, else `0`. -/
def agreeBit (g : Nat → Int) (a pivot : Nat) : Nat :=
  if g a = g pivot then 1 else 0

/-- 6-bit little-endian agreement word: `∑_{j=0}^{n-1} agreeBit g (pos j) pivot * 2^j`. -/
def wordAux (g : Nat → Int) (pos : Nat → Nat) (pivot : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => wordAux g pos pivot n + agreeBit g (pos n) pivot * (2 ^ n)

def leftWord (m : Nat) (g : Nat → Int) : Nat :=
  wordAux g (fun j => m - 1 - j) m 6

def rightWord (m : Nat) (g : Nat → Int) : Nat :=
  wordAux g (fun j => m + 2 + j) (m + 1) 6

theorem agreeBit_lt_two (g : Nat → Int) (a pivot : Nat) : agreeBit g a pivot < 2 := by
  unfold agreeBit
  split <;> omega

theorem wordAux_lt (g : Nat → Int) (pos : Nat → Nat) (pivot : Nat) :
    ∀ n, wordAux g pos pivot n < 2 ^ n
  | 0 => by simp [wordAux]
  | n + 1 => by
    have ih := wordAux_lt g pos pivot n
    have hb := agreeBit_lt_two g (pos n) pivot
    unfold wordAux
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
      rw [Nat.pow_succ]; omega
    rw [hpow]
    have hmul : agreeBit g (pos n) pivot * 2 ^ n ≤ 2 ^ n := by
      cases h : agreeBit g (pos n) pivot with
      | zero => simp
      | succ k =>
        have hk : k = 0 := by omega
        subst hk; simp
    omega

theorem leftWord_lt_64 (m : Nat) (g : Nat → Int) : leftWord m g < 64 :=
  wordAux_lt g (fun j => m - 1 - j) m 6

theorem rightWord_lt_64 (m : Nat) (g : Nat → Int) : rightWord m g < 64 :=
  wordAux_lt g (fun j => m + 2 + j) (m + 1) 6

/-- Reversal followed by optional negation so position `m` maps to `+1`. -/
def revNorm (m : Nat) (g : Nat → Int) : Nat → Int :=
  fun n => if g (m + 1) = 1 then revFun (2 * m) g n else -(revFun (2 * m) g n)

theorem isSign_revNorm {m : Nat} {g : Nat → Int} (hg : IsSign g) :
    IsSign (revNorm m g) := by
  intro n hn
  unfold revNorm
  split
  · exact isSign_revFun (N := 2 * m) hg n hn
  · have hr := isSign_revFun (N := 2 * m) hg n hn
    rcases hr with h1 | h2
    · right; omega
    · left; omega

theorem avoidsAP_revNorm {m k l : Nat} {g : Nat → Int}
    (hg : IsSign g) (hav : AvoidsAP g (2 * m) k l) :
    AvoidsAP (revNorm m g) (2 * m) k l := by
  unfold revNorm
  split
  · exact avoidsAP_rev_symm hg hav
  · exact avoidsAP_neg_symm (avoidsAP_rev_symm hg hav)

theorem revNorm_center_eq_one {m : Nat} {g : Nat → Int} (hm : 1 ≤ m) (hg : IsSign g) :
    revNorm m g m = 1 := by
  unfold revNorm revFun
  have h1 : 1 ≤ m := hm
  have h2 : m ≤ 2 * m := by omega
  have hidx : 2 * m + 1 - m = m + 1 := by omega
  simp only [h1, h2, and_self, ↓reduceIte, hidx]
  have hs := hg (m + 1) (by omega)
  split
  · assumption
  · rcases hs with hpos | hneg
    · contradiction
    · omega

theorem revNorm_center_right_eq {m : Nat} {g : Nat → Int} (hm : 1 ≤ m)
    (hg : IsSign g) (hgm : g m = 1) :
    revNorm m g (m + 1) = g (m + 1) := by
  unfold revNorm revFun
  have h1 : 1 ≤ m + 1 := by omega
  have h2 : m + 1 ≤ 2 * m := by omega
  have hidx : 2 * m + 1 - (m + 1) = m := by omega
  simp only [h1, h2, and_self, ↓reduceIte, hidx, hgm]
  have hs := hg (m + 1) (by omega)
  split
  · omega
  · rcases hs with hpos | hneg
    · contradiction
    · omega

theorem agreeBit_revNorm_left {m j : Nat} {g : Nat → Int} (hm : 7 ≤ m) (hj : j < 6)
    (hg : IsSign g) :
    agreeBit (revNorm m g) (m - 1 - j) m = agreeBit g (m + 2 + j) (m + 1) := by
  have hc : revNorm m g m = 1 := revNorm_center_eq_one (by omega) hg
  unfold agreeBit
  rw [hc]
  unfold revNorm revFun
  have h1 : 1 ≤ m - 1 - j := by omega
  have h2 : m - 1 - j ≤ 2 * m := by omega
  have hidx : 2 * m + 1 - (m - 1 - j) = m + 2 + j := by omega
  simp only [h1, h2, and_self, ↓reduceIte, hidx]
  have hs := hg (m + 1) (by omega)
  have ha := hg (m + 2 + j) (by omega)
  split
  · rename_i hpos
    rw [hpos]
  · rename_i hneg
    have hgm1 : g (m + 1) = -1 := by rcases hs with h | h <;> first | contradiction | exact h
    rw [hgm1]
    by_cases heq : g (m + 2 + j) = -1
    · simp [heq]
    · have hpos2 : g (m + 2 + j) = 1 := by rcases ha with h | h <;> first | exact h | contradiction
      simp [hpos2]

theorem agreeBit_revNorm_right {m j : Nat} {g : Nat → Int} (hm : 7 ≤ m) (hj : j < 6)
    (hg : IsSign g) (hgm : g m = 1) :
    agreeBit (revNorm m g) (m + 2 + j) (m + 1) = agreeBit g (m - 1 - j) m := by
  have hc : revNorm m g (m + 1) = g (m + 1) := revNorm_center_right_eq (by omega) hg hgm
  unfold agreeBit
  rw [hc, hgm]
  unfold revNorm revFun
  have h1 : 1 ≤ m + 2 + j := by omega
  have h2 : m + 2 + j ≤ 2 * m := by omega
  have hidx : 2 * m + 1 - (m + 2 + j) = m - 1 - j := by omega
  simp only [h1, h2, and_self, ↓reduceIte, hidx]
  have hs := hg (m + 1) (by omega)
  have ha := hg (m - 1 - j) (by omega)
  split
  · rename_i hpos
    rw [hpos]
  · rename_i hneg
    have hgm1 : g (m + 1) = -1 := by rcases hs with h | h <;> first | contradiction | exact h
    rw [hgm1]
    by_cases heq : g (m - 1 - j) = 1
    · simp [heq]
    · have hneg2 : g (m - 1 - j) = -1 := by rcases ha with h | h <;> first | contradiction | exact h
      simp [hneg2]

theorem wordAux_congr {g1 g2 : Nat → Int} {p1 p2 : Nat → Nat} {pv1 pv2 : Nat} :
    ∀ n, (∀ j, j < n → agreeBit g1 (p1 j) pv1 = agreeBit g2 (p2 j) pv2) →
      wordAux g1 p1 pv1 n = wordAux g2 p2 pv2 n
  | 0, _ => rfl
  | n + 1, h => by
    unfold wordAux
    rw [wordAux_congr n (fun j hj => h j (by omega)), h n (by omega)]

theorem leftWord_revNorm {m : Nat} {g : Nat → Int} (hm : 7 ≤ m) (hg : IsSign g) :
    leftWord m (revNorm m g) = rightWord m g := by
  unfold leftWord rightWord
  exact wordAux_congr 6 (fun j hj => agreeBit_revNorm_left hm hj hg)

theorem rightWord_revNorm {m : Nat} {g : Nat → Int} (hm : 7 ≤ m) (hg : IsSign g) (hgm : g m = 1) :
    rightWord m (revNorm m g) = leftWord m g := by
  unfold leftWord rightWord
  exact wordAux_congr 6 (fun j hj => agreeBit_revNorm_right hm hj hg hgm)

/-- **Main Even-Length Dihedral Canonicalization Theorem:**
    Every avoiding `±1`-coloring of `{1, ..., 2 * m}` (`m ≥ 7`) has a dihedral image `h`
    with `h m = 1`, `rightWord m h ≤ leftWord m h`, and `leftWord m h < 64`. -/
theorem exists_avoidsAP_even_dihedral_canon {m k l : Nat} (hm : 7 ≤ m)
    (hex : ∃ f : Nat → Int, IsSign f ∧ AvoidsAP f (2 * m) k l) :
    ∃ h : Nat → Int, IsSign h ∧ AvoidsAP h (2 * m) k l ∧
      h m = 1 ∧ rightWord m h ≤ leftWord m h ∧ leftWord m h < 64 := by
  rcases hex with ⟨f, hf, hav⟩
  have ⟨g, hg, hgv, hgm⟩ : ∃ g : Nat → Int, IsSign g ∧ AvoidsAP g (2 * m) k l ∧ g m = 1 := by
    rcases hf m (by omega) with hpos | hneg
    · exact ⟨f, hf, hav, hpos⟩
    · refine ⟨fun n => -f n, ?_, avoidsAP_neg_symm hav, ?_⟩
      · intro n hn
        dsimp only
        rcases hf n hn with h1 | h2
        · right; omega
        · left; omega
      · dsimp only; omega
  by_cases hle : rightWord m g ≤ leftWord m g
  · exact ⟨g, hg, hgv, hgm, hle, leftWord_lt_64 m g⟩
  · refine ⟨revNorm m g, isSign_revNorm hg, avoidsAP_revNorm hg hgv,
      revNorm_center_eq_one (by omega) hg, ?_, leftWord_lt_64 m (revNorm m g)⟩
    rw [leftWord_revNorm hm hg, rightWord_revNorm hm hg hgm]
    omega

/-- Predicate matching the 14 unit assumptions of canonical case `(relPos, wL, wR)`. -/
def MatchesCase (m : Nat) (relPos : Bool) (wL wR : Nat) (h : Nat → Int) : Prop :=
  h m = 1 ∧
  (h (m + 1) = if relPos then 1 else -1) ∧
  leftWord m h = wL ∧
  rightWord m h = wR

/-- **End-to-End `N(7, 5) = 176` Upper-Bound Bridge to `ForcesDiscrepancyInt 7 5 176`:**
    If every one of the `2 * 64 * 65 / 2 = 4,160` canonical `(relPos, wL, wR)` cases
    (`wR ≤ wL < 64`) admits no avoiding `±1`-coloring of `{1, ..., 176}`, then
    `ForcesDiscrepancyInt 7 5 176` holds. -/
theorem forcesDiscrepancyInt_N7_5_176_of_all_4160_cases
    (href : ∀ (relPos : Bool) (wL wR : Nat), wR ≤ wL → wL < 64 →
      ¬ ∃ h : Nat → Int, IsSign h ∧ AvoidsAP h 176 7 5 ∧ MatchesCase 88 relPos wL wR h) :
    ForcesDiscrepancyInt 7 5 176 := by
  rw [forcesDiscrepancyInt_iff_no_avoidsAP]
  intro f hfs hav
  let f' : Nat → Int := fun n => if n ≤ 176 then f n else 1
  have hf' : IsSign f' := by
    intro n hn
    dsimp only [f']
    split
    · exact hfs n hn (by assumption)
    · left; rfl
  have hav' : AvoidsAP f' 176 7 5 := by
    intro a d ha hd hbound
    have hsum : apSum f' a d 7 = apSum f a d 7 := by
      have aux : ∀ r, r ≤ 7 → apSum f' a d r = apSum f a d r := by
        intro r hr
        induction r with
        | zero => rfl
        | succ r ih =>
          simp only [apSum]
          have hmul : r * d ≤ 6 * d := Nat.mul_le_mul_right d (by omega)
          have h1 : a + r * d ≤ 176 := by omega
          rw [ih (by omega)]
          dsimp only [f']
          simp [h1]
      exact aux 7 (by omega)
    rw [hsum]
    exact hav a d ha hd hbound
  have ⟨h, hh, hhv, hhm, hle, hlt⟩ :=
    exists_avoidsAP_even_dihedral_canon (m := 88) (k := 7) (l := 5) (by omega) ⟨f', hf', hav'⟩
  have h89 := hh 89 (by omega)
  by_cases hp : h 89 = 1
  · exact href true (leftWord 88 h) (rightWord 88 h) hle hlt
      ⟨h, hh, hhv, hhm, by simp [hp], rfl, rfl⟩
  · have h89m : h 89 = -1 := by rcases h89 with h1 | h2 <;> first | contradiction | exact h2
    exact href false (leftWord 88 h) (rightWord 88 h) hle hlt
      ⟨h, hh, hhv, hhm, by simp [h89m], rfl, rfl⟩

theorem canonical_case_count_eq_4160 : 2 * (64 * 65 / 2) = 4160 := by rfl

#print axioms exists_avoidsAP_even_dihedral_canon
#print axioms forcesDiscrepancyInt_N7_5_176_of_all_4160_cases
#print axioms canonical_case_count_eq_4160

end N75OrbitCert
