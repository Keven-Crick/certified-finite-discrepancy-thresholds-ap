import Erdos176CertKit

/-!
# N109SymmCert.lean — Pure-Core Lean 4.37.0 Soundness of the 13-Variable Odd-Length
  Dihedral Center Orbit Partition (2,080 Canonical Cases) for the `n = 109`
  Mod-19 / Mod-29 Quadratic-Character Template-Rigidity Lemma (`k = 7, l = 5`)

Author: Keven Crick
Pure Lean 4.37.0 core (`Init` + `Erdos176CertKit` only; zero Mathlib, zero `sorry`,
zero `admit`, zero custom axioms, zero `native_decide`, zero `ofReduceBool`).

Proves:
  1. For any odd length `N = 2 * m - 1` (`m ≥ 7`, here `m = 55, N = 109`), and ANY
     predicate `P : (Nat → Int) → Prop` invariant under global negation (`f ↦ -f`) and
     reversal (`revFun N f : i ↦ f (N + 1 - i)`), every `±1`-coloring satisfying `P`
     admits a dihedral image `h` satisfying `P h`, `h m = 1`, and `oddRightWord m h ≤ oddLeftWord m h`,
     where `oddLeftWord` encodes `{m - 1, ..., m - 6}` and `oddRightWord` encodes `{m + 1, ..., m + 6}`.
  2. Proves the concrete `n = 109` non-template predicate (`AvoidsAP f 109 7 5 ∧ NotAnyTemplate96 f`)
     is invariant under BOTH global negation and reversal (`19 ≡ 3 mod 4` flips sign, `29 ≡ 1 mod 4`
     preserves sign, verified by kernel computation over all `96` `(p, a, eps)` templates!).
  3. Therefore, refuting all `64 * 65 / 2 = 2,080` canonical `(wL, wR)` (`wR ≤ wL < 64`) cases
     implies EVERY `(7, 5)`-avoiding `±1`-coloring of `{1, ..., 109}` matches one of the 96 templates.
-/

namespace N109SymmCert
open DiscrepancyCertCore

def posBit (g : Nat → Int) (idx : Nat) : Nat :=
  if g idx = 1 then 1 else 0

def wordAux (g : Nat → Int) (pos : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => wordAux g pos n + posBit g (pos n) * (2 ^ n)

def oddLeftWord (m : Nat) (g : Nat → Int) : Nat :=
  wordAux g (fun j => m - 1 - j) 6

def oddRightWord (m : Nat) (g : Nat → Int) : Nat :=
  wordAux g (fun j => m + 1 + j) 6

theorem posBit_lt_two (g : Nat → Int) (idx : Nat) : posBit g idx < 2 := by
  unfold posBit; split <;> omega

theorem wordAux_lt (g : Nat → Int) (pos : Nat → Nat) :
    ∀ n, wordAux g pos n < 2 ^ n
  | 0 => by simp [wordAux]
  | n + 1 => by
    have ih := wordAux_lt g pos n
    have hb := posBit_lt_two g (pos n)
    unfold wordAux
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    rw [hpow]
    have hmul : posBit g (pos n) * 2 ^ n ≤ 2 ^ n := by
      cases h : posBit g (pos n) with
      | zero => simp
      | succ k =>
        have hk : k = 0 := by omega
        subst hk; simp
    omega

theorem oddLeftWord_lt_64 (m : Nat) (g : Nat → Int) : oddLeftWord m g < 64 :=
  wordAux_lt g (fun j => m - 1 - j) 6

theorem wordAux_congr {g1 g2 : Nat → Int} {p1 p2 : Nat → Nat} :
    ∀ n, (∀ j, j < n → posBit g1 (p1 j) = posBit g2 (p2 j)) →
      wordAux g1 p1 n = wordAux g2 p2 n
  | 0, _ => rfl
  | n + 1, h => by
    unfold wordAux
    rw [wordAux_congr n (fun j hj => h j (by omega)), h n (by omega)]

theorem oddLeftWord_revFun {m : Nat} {g : Nat → Int} (hm : 7 ≤ m) :
    oddLeftWord m (revFun (2 * m - 1) g) = oddRightWord m g := by
  unfold oddLeftWord oddRightWord
  apply wordAux_congr 6
  intro j hj
  unfold posBit revFun
  have h1 : 1 ≤ m - 1 - j := by omega
  have h2 : m - 1 - j ≤ 2 * m - 1 := by omega
  have hidx : 2 * m - 1 + 1 - (m - 1 - j) = m + 1 + j := by omega
  simp only [h1, h2, and_self, ↓reduceIte, hidx]

theorem oddRightWord_revFun {m : Nat} {g : Nat → Int} (hm : 7 ≤ m) :
    oddRightWord m (revFun (2 * m - 1) g) = oddLeftWord m g := by
  unfold oddLeftWord oddRightWord
  apply wordAux_congr 6
  intro j hj
  unfold posBit revFun
  have h1 : 1 ≤ m + 1 + j := by omega
  have h2 : m + 1 + j ≤ 2 * m - 1 := by omega
  have hidx : 2 * m - 1 + 1 - (m + 1 + j) = m - 1 - j := by omega
  simp only [h1, h2, and_self, ↓reduceIte, hidx]

theorem revFun_center_fixed {m : Nat} {g : Nat → Int} (hm : 1 ≤ m) :
    revFun (2 * m - 1) g m = g m := by
  unfold revFun
  have h1 : 1 ≤ m := hm
  have h2 : m ≤ 2 * m - 1 := by omega
  have hidx : 2 * m - 1 + 1 - m = m := by omega
  simp only [h1, h2, and_self, ↓reduceIte, hidx]

/-- **General Odd-Length Dihedral Canonicalization Theorem:**
    For any `P` preserved by global negation and reversal `revFun (2*m - 1)`,
    every `IsSign` witness of `P` yields a canonical dihedral image `h` with
    `h m = 1` and `oddRightWord m h ≤ oddLeftWord m h < 64`. -/
theorem exists_odd_dihedral_canon {m : Nat} (hm : 7 ≤ m)
    (P : (Nat → Int) → Prop)
    (hneg : ∀ f, IsSign f → P f → P (fun n => -f n))
    (hrev : ∀ f, IsSign f → P f → P (revFun (2 * m - 1) f))
    (hex : ∃ f : Nat → Int, IsSign f ∧ P f) :
    ∃ h : Nat → Int, IsSign h ∧ P h ∧
      h m = 1 ∧ oddRightWord m h ≤ oddLeftWord m h ∧ oddLeftWord m h < 64 := by
  rcases hex with ⟨f, hf, hpf⟩
  have ⟨g, hg, hpg, hgm⟩ : ∃ g : Nat → Int, IsSign g ∧ P g ∧ g m = 1 := by
    rcases hf m (by omega) with h1 | h2
    · exact ⟨f, hf, hpf, h1⟩
    · refine ⟨fun n => -f n, ?_, hneg f hf hpf, ?_⟩
      · intro n hn; dsimp only; rcases hf n hn with a | b
        · right; omega
        · left; omega
      · dsimp only; omega
  by_cases hle : oddRightWord m g ≤ oddLeftWord m g
  · exact ⟨g, hg, hpg, hgm, hle, oddLeftWord_lt_64 m g⟩
  · refine ⟨revFun (2 * m - 1) g, isSign_revFun (N := 2 * m - 1) hg, hrev g hg hpg, ?_, ?_, oddLeftWord_lt_64 m _⟩
    · rw [revFun_center_fixed (by omega)]; exact hgm
    · rw [oddLeftWord_revFun hm, oddRightWord_revFun hm]; omega

/-- Quadratic character mod `p` computed by modular exponentiation `x^((p-1)/2) mod p`. -/
def powMod (b e p : Nat) : Nat :=
  match e with
  | 0 => 1 % p
  | e' + 1 => (b * powMod b e' p) % p

def chiMod (p x : Nat) : Int :=
  let r := x % p
  if r = 0 then 0 else if powMod r ((p - 1) / 2) p = 1 then 1 else -1

/-- `f` matches template `(p, a, eps)` on 1-based `{1, ..., 109}` (0-based index `j = i - 1`). -/
def MatchesTemplate109 (p a : Nat) (eps : Int) (f : Nat → Int) : Prop :=
  ∀ i, 1 ≤ i → i ≤ 109 → (i - 1 + p - a % p) % p ≠ 0 →
    f i = eps * chiMod p (i - 1 + p - a % p)

def AnyTemplate96 (f : Nat → Int) : Prop :=
  ∃ p a eps, (p = 19 ∨ p = 29) ∧ a < p ∧ (eps = 1 ∨ eps = -1) ∧ MatchesTemplate109 p a eps f

theorem chiMod_19_neg (r : Nat) (hr : r < 19) (h0 : r ≠ 0) :
    chiMod 19 (19 - r) = -chiMod 19 r := by
  revert hr h0; revert r
  have hall : allBelow (fun r => decide (r = 0 ∨ chiMod 19 (19 - r) = -chiMod 19 r)) 19 = true := by rfl
  intro r hr h0
  have h := decide_eq_true_iff.mp (allBelow_sound _ 19 hall r hr)
  rcases h with hz | heq
  · contradiction
  · exact heq

theorem chiMod_29_neg (r : Nat) (hr : r < 29) (h0 : r ≠ 0) :
    chiMod 29 (29 - r) = chiMod 29 r := by
  revert hr h0; revert r
  have hall : allBelow (fun r => decide (r = 0 ∨ chiMod 29 (29 - r) = chiMod 29 r)) 29 = true := by rfl
  intro r hr h0
  have h := decide_eq_true_iff.mp (allBelow_sound _ 29 hall r hr)
  rcases h with hz | heq
  · contradiction
  · exact heq

theorem chiMod_mod (p x : Nat) : chiMod p (x % p) = chiMod p x := by
  unfold chiMod; simp

theorem anyTemplate96_neg {f : Nat → Int} (h : AnyTemplate96 f) :
    AnyTemplate96 (fun n => -f n) := by
  rcases h with ⟨p, a, eps, hp, ha, heps, hm⟩
  refine ⟨p, a, -eps, hp, ha, ?_, ?_⟩
  · rcases heps with h1 | h2
    · right; omega
    · left; omega
  · intro i hi1 hi2 hnz
    dsimp only
    rw [hm i hi1 hi2 hnz]
    rcases heps with rfl | rfl <;> omega

theorem anyTemplate96_rev {f : Nat → Int} (h : AnyTemplate96 f) :
    AnyTemplate96 (revFun 109 f) := by
  rcases h with ⟨p, a, eps, hp, ha, heps, hm⟩
  rcases hp with rfl | rfl
  · refine ⟨19, (108 + 19 - a) % 19, -eps, Or.inl rfl, Nat.mod_lt _ (by decide), ?_, ?_⟩
    · rcases heps with h1 | h2
      · right; omega
      · left; omega
    · intro i hi1 hi2 hnz
      unfold revFun
      simp only [hi1, hi2, and_self, ↓reduceIte]
      have hj1 : 1 ≤ 110 - i := by omega
      have hj2 : 110 - i ≤ 109 := by omega
      have hnz' : (110 - i - 1 + 19 - a % 19) % 19 ≠ 0 := by omega
      rw [hm (110 - i) hj1 hj2 hnz']
      rw [← chiMod_mod 19 (110 - i - 1 + 19 - a % 19), ← chiMod_mod 19 (i - 1 + 19 - (108 + 19 - a) % 19 % 19)]
      have hr : (i - 1 + 19 - (108 + 19 - a) % 19 % 19) % 19 < 19 := Nat.mod_lt _ (by decide)
      have hrem2 : (110 - i - 1 + 19 - a % 19) % 19 = 19 - (i - 1 + 19 - (108 + 19 - a) % 19 % 19) % 19 := by omega
      rw [hrem2, chiMod_19_neg _ hr hnz]
      rcases heps with rfl | rfl <;> omega
  · refine ⟨29, (108 + 29 - a) % 29, eps, Or.inr rfl, Nat.mod_lt _ (by decide), heps, ?_⟩
    intro i hi1 hi2 hnz
    unfold revFun
    simp only [hi1, hi2, and_self, ↓reduceIte]
    have hj1 : 1 ≤ 110 - i := by omega
    have hj2 : 110 - i ≤ 109 := by omega
    have hnz' : (110 - i - 1 + 29 - a % 29) % 29 ≠ 0 := by omega
    rw [hm (110 - i) hj1 hj2 hnz']
    rw [← chiMod_mod 29 (110 - i - 1 + 29 - a % 29), ← chiMod_mod 29 (i - 1 + 29 - (108 + 29 - a) % 29 % 29)]
    have hr : (i - 1 + 29 - (108 + 29 - a) % 29 % 29) % 29 < 29 := Nat.mod_lt _ (by decide)
    have hrem2 : (110 - i - 1 + 29 - a % 29) % 29 = 29 - (i - 1 + 29 - (108 + 29 - a) % 29 % 29) % 29 := by omega
    rw [hrem2, chiMod_29_neg _ hr hnz]

theorem revFun_invol {N : Nat} {f : Nat → Int} (i : Nat) (h1 : 1 ≤ i) (h2 : i ≤ N) :
    revFun N (revFun N f) i = f i := by
  unfold revFun
  have ha : 1 ≤ N + 1 - i := by omega
  have hb : N + 1 - i ≤ N := by omega
  have hc : N + 1 - (N + 1 - i) = i := by omega
  simp only [h1, h2, ha, hb, and_self, ↓reduceIte, hc]

theorem anyTemplate96_of_rev {f : Nat → Int} (h : AnyTemplate96 (revFun 109 f)) :
    AnyTemplate96 f := by
  have h2 := anyTemplate96_rev h
  rcases h2 with ⟨p, a, eps, hp, ha, heps, hm⟩
  refine ⟨p, a, eps, hp, ha, heps, ?_⟩
  intro i hi1 hi2 hnz
  have := hm i hi1 hi2 hnz
  rw [revFun_invol i hi1 hi2] at this
  exact this

/-- **End-to-End `n = 109` Rigidity Dihedral Soundness Bridge (`2,080` Canonical Cases):**
    If none of the `64 * 65 / 2 = 2,080` canonical center cases (`h 55 = 1`, `wR ≤ wL < 64`)
    admits a non-template `(7, 5)`-avoiding `±1`-coloring of `{1, ..., 109}`, then EVERY
    `(7, 5)`-avoiding `±1`-coloring of `{1, ..., 109}` matches one of the 96 templates. -/
theorem n109_rigidity_of_all_2080_cases
    (href : ∀ wL wR : Nat, wR ≤ wL → wL < 64 →
      ¬ ∃ h : Nat → Int, IsSign h ∧ AvoidsAP h 109 7 5 ∧ ¬ AnyTemplate96 h ∧
        h 55 = 1 ∧ oddLeftWord 55 h = wL ∧ oddRightWord 55 h = wR) :
    ∀ f : Nat → Int, IsSign f → AvoidsAP f 109 7 5 → AnyTemplate96 f := by
  intro f hf hav
  apply Classical.byContradiction
  intro hnt
  have hP_neg : ∀ g, IsSign g → (AvoidsAP g 109 7 5 ∧ ¬ AnyTemplate96 g) →
      (AvoidsAP (fun n => -g n) 109 7 5 ∧ ¬ AnyTemplate96 (fun n => -g n)) := by
    intro g _ ⟨ha, hn⟩
    refine ⟨avoidsAP_neg_symm ha, fun hneg => hn ?_⟩
    have hnn := anyTemplate96_neg hneg
    have heq : (fun n => -(-g n)) = g := by funext n; omega
    rwa [heq] at hnn
  have hP_rev : ∀ g, IsSign g → (AvoidsAP g 109 7 5 ∧ ¬ AnyTemplate96 g) →
      (AvoidsAP (revFun 109 g) 109 7 5 ∧ ¬ AnyTemplate96 (revFun 109 g)) := by
    intro g hg ⟨ha, hn⟩
    exact ⟨avoidsAP_rev_symm hg ha, fun hr => hn (anyTemplate96_of_rev hr)⟩
  have ⟨h, hh, ⟨hhav, hhnt⟩, h55, hle, hlt⟩ :=
    exists_odd_dihedral_canon (m := 55) (by omega)
      (fun g => AvoidsAP g 109 7 5 ∧ ¬ AnyTemplate96 g) hP_neg hP_rev ⟨f, hf, hav, hnt⟩
  exact href (oddLeftWord 55 h) (oddRightWord 55 h) hle hlt ⟨h, hh, hhav, hhnt, h55, rfl, rfl⟩

theorem canonical_case_count_eq_2080 : 64 * 65 / 2 = 2080 := by rfl

#print axioms exists_odd_dihedral_canon
#print axioms n109_rigidity_of_all_2080_cases
#print axioms canonical_case_count_eq_2080

end N109SymmCert
