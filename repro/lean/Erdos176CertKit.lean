/-!
# Erdos176CertKit.lean — Pure-Core Lean 4.37.0 Formalization of Discrepancy Bounds,
  Dihedral Symmetry Breaking (`x_p = +1` and `(x_u = +1 ∨ x_v = -1)`), and Adaptive
  Cube-and-Conquer Partition Soundness for Erdős Problem #176

Self-contained pure-core Lean 4 module (zero imports beyond `Init`, zero `sorry`,
zero `admit`, zero custom axioms, zero `native_decide`, zero `ofReduceBool`,
zero `unsafe`/`partial`/`opaque`), extending `Erdos176CertKit.lean` with Section 7
(arbitrary-pivot sign-flip + reflection/reversal dihedral symmetry breaking):

1. **Section 1 — Classical Erdős Discrepancy Problem (EDP) Soundness & Parity Extension**:
   - `edpSum_mod2`, `edp_odd_parity_extension`, `cm_discrepancy_reduction`,
     `cm_hasDiscrepancyAtMost_of_d1`, `checkEDP_sound`.
2. **Section 2 — Erdős Problem #176 `N(k, l)` Soundness, Parity & Cardinality Equivalence**:
   - `apSum_mod2`, `apSum_parity_reduction`, `checkAvoidsAP_sound`,
     `avoids_implies_maxSame`, `avoidsAP_iff_maxSame`.
3. **Section 3 — Concrete Kernel-Verified Lower-Bound Witness Theorems (pure `rfl`)**:
   - `witness_N_3_2_ge_9`, `witness_N_5_2_ge_22`, `witness_N_4_4_ge_35`, `witness_EDP_C1_ge_11`.
4. **Section 4 — Symmetry Breaking & Cube-Tree Soundness Extensions (Symmetry Breaking and Cube-Tree Soundness)**:
   - `avoidsAP_neg_symm`: `AvoidsAP f N k l → AvoidsAP (fun n => -f n) N k l`;
   - `exists_avoidsAP_with_one_pos`: if an avoiding `±1` coloring exists, one with `f 1 = 1`
     exists (formally certifying `x_1 = +1` symmetry breaking);
   - `no_avoidsAP_of_no_one_pos`: contrapositive reduction for UNSAT proofs;
   - `SplitTree`, `SatisfiesAssums`, `AllLeavesRefute`, and `SplitTree.unsat_of_all_leaves_unsat`:
     if every leaf of an arbitrary binary `SplitTree` (covering `{0,1}^12` root partition AND
     arbitrary recursive sub-splitting) refutes `P`, then `∀ tau, ¬ P tau`;
   - `SplitTree.no_avoidsAP_of_all_leaves_unsat`: end-to-end soundness connecting an arbitrary
     verified adaptive `SplitTree` with `x_1 = +1` symmetry breaking to `¬ ∃ f, IsSign f ∧ AvoidsAP f N k l`.
-/

namespace DiscrepancyCertCore

/-! ## Section 0: Core Integer, Sign, List, and Bounded-Quantifier Helpers -/

/-- Integer absolute value as an `Int`, unfolding cleanly for `omega`. -/
def iabs (x : Int) : Int :=
  if 0 ≤ x then x else -x

theorem iabs_nonneg (x : Int) : 0 ≤ iabs x := by
  unfold iabs; split <;> omega

theorem iabs_neg (x : Int) : iabs (-x) = iabs x := by
  unfold iabs; split <;> split <;> omega

theorem iabs_le_iff (x b : Int) : iabs x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  unfold iabs; split <;> constructor <;> intro h <;> omega

theorem iabs_lt_iff (x b : Int) : iabs x < b ↔ -b < x ∧ x < b := by
  unfold iabs; split <;> constructor <;> intro h <;> omega

theorem iabs_mul_sign {c : Int} (hc : c = 1 ∨ c = -1) (x : Int) :
    iabs (c * x) = iabs x := by
  rcases hc with rfl | rfl
  · rw [Int.one_mul]
  · rw [Int.neg_mul, Int.one_mul, iabs_neg]

theorem bool_and_eq_true {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true := by
  cases a <;> cases b <;> simp at h ⊢

/-- A function `f : Nat → Int` is `±1`-valued on all positive integers `n ≥ 1`. -/
def IsSign (f : Nat → Int) : Prop :=
  ∀ n : Nat, 1 ≤ n → f n = 1 ∨ f n = -1

/-- Convert `Bool` to `±1 : Int` (`true ↦ +1`, `false ↦ -1`). -/
def boolSign : Bool → Int
  | true => 1
  | false => -1

/-- Convert `Bool` to `{0, 1} : Nat` (`true ↦ 1`, `false ↦ 0`). -/
def boolNat : Bool → Nat
  | true => 1
  | false => 0

/-- Safe 0-indexed `List Bool` lookup by structural recursion (fast kernel `rfl`). -/
def listGetBool : List Bool → Nat → Bool
  | [], _ => true
  | b :: _, 0 => b
  | _ :: tl, n + 1 => listGetBool tl n

/-- 1-indexed `Nat → Int` sequence extracted from `xs : List Bool`. -/
def ofList (xs : List Bool) : Nat → Int
  | 0 => 1
  | n + 1 => boolSign (listGetBool xs n)

theorem ofList_of_pos (xs : List Bool) {n : Nat} (hn : 1 ≤ n) :
    ofList xs n = boolSign (listGetBool xs (n - 1)) := by
  cases n with
  | zero => omega
  | succ _ => rfl

theorem ofList_isSign (xs : List Bool) : IsSign (ofList xs) := by
  intro n _
  cases n with
  | zero => exact Or.inl rfl
  | succ m =>
    simp only [ofList]
    cases listGetBool xs m
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- Bounded Boolean universal quantifier over `{0, ..., n - 1}` via structural recursion. -/
def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => allBelow p n && p n

theorem allBelow_sound (p : Nat → Bool) :
    ∀ n : Nat, allBelow p n = true → ∀ i : Nat, i < n → p i = true := by
  intro n
  induction n with
  | zero =>
    intro _ i hi
    omega
  | succ n ih =>
    intro h i hi
    simp only [allBelow] at h
    have hsplit := bool_and_eq_true h
    by_cases hlt : i < n
    · exact ih hsplit.1 i hlt
    · have heq : i = n := by omega
      rw [heq]
      exact hsplit.2

/-! ## Section 1: Classical Erdős Discrepancy Problem (EDP) -/

/-- Homogeneous arithmetic progression sum `∑_{i=1}^{k} f(i * d)`. -/
def edpSum (f : Nat → Int) (d : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => edpSum f d k + f ((k + 1) * d)

/-- Classical EDP discrepancy bound `≤ C` on `{1, ..., N}`. -/
def HasDiscrepancyAtMost (f : Nat → Int) (N C : Nat) : Prop :=
  ∀ d k : Nat, 1 ≤ d → 1 ≤ k → k * d ≤ N → iabs (edpSum f d k) ≤ (C : Int)

theorem hasDiscrepancyAtMost_all_k {f : Nat → Int} {N C : Nat}
    (h : HasDiscrepancyAtMost f N C) {d k : Nat} (hd : 1 ≤ d) (hkd : k * d ≤ N) :
    iabs (edpSum f d k) ≤ (C : Int) := by
  cases k with
  | zero =>
    simp only [edpSum]
    unfold iabs; split <;> omega
  | succ m =>
    exact h d (m + 1) hd (by omega) hkd

/-- **Theorem 1.1 (EDP Parity Invariant):**
    For any `±1`-valued sequence `f`, `edpSum f d k` has the same parity as `k`. -/
theorem edpSum_mod2 {f : Nat → Int} (hf : IsSign f) (d k : Nat) (hd : 1 ≤ d) :
    edpSum f d k % 2 = ((k % 2 : Nat) : Int) := by
  induction k with
  | zero =>
    simp only [edpSum]
    omega
  | succ k ih =>
    simp only [edpSum]
    have hpos : 1 ≤ (k + 1) * d := by
      have h1 : 1 * 1 ≤ (k + 1) * d := Nat.mul_le_mul (by omega) hd
      omega
    have hsign : f ((k + 1) * d) = 1 ∨ f ((k + 1) * d) = -1 := hf ((k + 1) * d) hpos
    rcases hsign with h1 | hm1
    · rw [h1]; omega
    · rw [hm1]; omega

/-- **Theorem 1.2 (Classical EDP Odd-Parity Extension Theorem):**
    If `N` is even, `C` is odd, `f` takes values in `{-1, +1}`, and `HasDiscrepancyAtMost f N C`,
    then ANY `±1` extension of `f` to `N + 1` automatically satisfies `HasDiscrepancyAtMost f (N + 1) C`. -/
theorem edp_odd_parity_extension {f : Nat → Int} {N C : Nat}
    (hf : IsSign f) (hNeven : N % 2 = 0) (hCodd : C % 2 = 1)
    (hN : HasDiscrepancyAtMost f N C) :
    HasDiscrepancyAtMost f (N + 1) C := by
  intro d k hd hk hkd
  by_cases hle : k * d ≤ N
  · exact hN d k hd hk hle
  · have heq : k * d = N + 1 := by omega
    have hkodd : k % 2 = 1 := by
      by_cases hpar : k % 2 = 0
      · have hkd_even : (k * d) % 2 = 0 := by
          have hk2 : k = 2 * (k / 2) := by omega
          have hmul : k * d = 2 * ((k / 2) * d) :=
            Eq.trans (congrArg (· * d) hk2) (Nat.mul_assoc 2 (k / 2) d)
          omega
        omega
      · omega
    cases k with
    | zero => omega
    | succ m =>
      have hmeven : m % 2 = 0 := by omega
      have hmd : m * d ≤ N := by
        have hexp : (m + 1) * d = m * d + d := by
          rw [Nat.mul_comm (m + 1) d, Nat.mul_add, Nat.mul_one, Nat.mul_comm d m]
        omega
      have hprev_le : iabs (edpSum f d m) ≤ (C : Int) :=
        hasDiscrepancyAtMost_all_k hN hd hmd
      have hprev_mod : edpSum f d m % 2 = ((m % 2 : Nat) : Int) := edpSum_mod2 hf d m hd
      rw [hmeven] at hprev_mod
      have hprev_strict : iabs (edpSum f d m) ≤ (C : Int) - 1 := by
        rw [iabs_le_iff] at hprev_le ⊢
        omega
      have hsign : f ((m + 1) * d) = 1 ∨ f ((m + 1) * d) = -1 := hf ((m + 1) * d) (by omega)
      simp only [edpSum]
      rw [iabs_le_iff] at hprev_strict ⊢
      rcases hsign with h1 | hm1
      · rw [h1]; omega
      · rw [hm1]; omega

/-- Complete multiplicativity predicate on positive integers `a, b ≥ 1`. -/
def IsCompletelyMultiplicative (f : Nat → Int) : Prop :=
  ∀ a b : Nat, 1 ≤ a → 1 ≤ b → f (a * b) = f a * f b

theorem edpSum_cm_factor {f : Nat → Int} (hcm : IsCompletelyMultiplicative f)
    {d : Nat} (hd : 1 ≤ d) :
    ∀ k : Nat, edpSum f d k = f d * edpSum f 1 k := by
  intro k
  induction k with
  | zero =>
    simp only [edpSum]
    rw [Int.mul_comm, Int.zero_mul]
  | succ k ih =>
    simp only [edpSum]
    rw [ih, Int.mul_add]
    have h1 : f ((k + 1) * d) = f (k + 1) * f d := hcm (k + 1) d (by omega) hd
    have h2 : (k + 1) * 1 = k + 1 := Nat.mul_one (k + 1)
    rw [h1, h2, Int.mul_comm (f d) (f (k + 1))]

/-- **Theorem 1.3 (Completely Multiplicative Discrepancy Reduction):**
    If `f` is completely multiplicative and `±1`-valued, then `|edpSum f d k| = |edpSum f 1 k|`
    for all `d ≥ 1` and `k`. -/
theorem cm_discrepancy_reduction {f : Nat → Int}
    (hf : IsSign f) (hcm : IsCompletelyMultiplicative f)
    {d k : Nat} (hd : 1 ≤ d) :
    iabs (edpSum f d k) = iabs (edpSum f 1 k) := by
  rw [edpSum_cm_factor hcm hd k]
  exact iabs_mul_sign (hf d hd) (edpSum f 1 k)

/-- **Corollary 1.4:** For completely multiplicative `±1` sequences, `d = 1` alone
    determines `HasDiscrepancyAtMost f N C` across all homogeneous APs. -/
theorem cm_hasDiscrepancyAtMost_of_d1 {f : Nat → Int} {N C : Nat}
    (hf : IsSign f) (hcm : IsCompletelyMultiplicative f)
    (hd1 : ∀ k : Nat, 1 ≤ k → k ≤ N → iabs (edpSum f 1 k) ≤ (C : Int)) :
    HasDiscrepancyAtMost f N C := by
  intro d k hd hk hkd
  rw [cm_discrepancy_reduction hf hcm hd]
  have hkN : k ≤ N := by
    have h1 : k * 1 ≤ k * d := Nat.mul_le_mul_left k hd
    rw [Nat.mul_one] at h1
    omega
  exact hd1 k hk hkN

/-- Pure-`Nat` count of `+1` entries in `d, 2*d, ..., k*d` (fast kernel `rfl`). -/
def edpPlusBool (xs : List Bool) (d : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => edpPlusBool xs d k + boolNat (listGetBool xs ((k + 1) * d - 1))

theorem edpSum_ofList_eq (xs : List Bool) (d : Nat) (hd : 1 ≤ d) :
    ∀ k : Nat, edpSum (ofList xs) d k = 2 * (edpPlusBool xs d k : Int) - (k : Int) := by
  intro k
  induction k with
  | zero =>
    simp only [edpSum, edpPlusBool]
    omega
  | succ k ih =>
    simp only [edpSum, edpPlusBool]
    have hpos : 1 ≤ (k + 1) * d := by
      have h1 : 1 * 1 ≤ (k + 1) * d := Nat.mul_le_mul (by omega) hd
      omega
    rw [ofList_of_pos xs hpos]
    cases listGetBool xs ((k + 1) * d - 1) <;> simp only [boolSign, boolNat] <;> omega

def checkEDPStep (xs : List Bool) (C d k : Nat) : Bool :=
  let p := edpPlusBool xs d k
  decide (k ≤ 2 * p + C) && decide (2 * p ≤ k + C)

theorem checkEDPStep_sound (xs : List Bool) (C d k : Nat) (hd : 1 ≤ d)
    (h : checkEDPStep xs C d k = true) :
    iabs (edpSum (ofList xs) d k) ≤ (C : Int) := by
  unfold checkEDPStep at h
  dsimp only at h
  have hsplit := bool_and_eq_true h
  have hlo : k ≤ 2 * edpPlusBool xs d k + C := decide_eq_true_iff.mp hsplit.1
  have hhi : 2 * edpPlusBool xs d k ≤ k + C := decide_eq_true_iff.mp hsplit.2
  have heq := edpSum_ofList_eq xs d hd k
  rw [heq, iabs_le_iff]
  omega

/-- Executable exact checker for Classical EDP discrepancy `≤ C` on `xs : List Bool`. -/
def checkEDP (xs : List Bool) (C : Nat) : Bool :=
  allBelow (fun d0 =>
    allBelow (fun k0 =>
      if (k0 + 1) * (d0 + 1) ≤ xs.length then
        checkEDPStep xs C (d0 + 1) (k0 + 1)
      else true) xs.length) xs.length

/-- **Theorem 1.5 (Soundness of Executable EDP Checker):**
    If `checkEDP xs C = true`, then `ofList xs` has discrepancy `≤ C` on `{1, ..., xs.length}`. -/
theorem checkEDP_sound (xs : List Bool) (C : Nat)
    (h : checkEDP xs C = true) :
    HasDiscrepancyAtMost (ofList xs) xs.length C := by
  intro d k hd hk hkd
  have hd_le : d ≤ xs.length := by
    have h1 : 1 * d ≤ k * d := Nat.mul_le_mul_right d hk
    rw [Nat.mul_comm 1 d, Nat.mul_one] at h1
    omega
  have hk_le : k ≤ xs.length := by
    have h1 : k * 1 ≤ k * d := Nat.mul_le_mul_left k hd
    rw [Nat.mul_one] at h1
    omega
  unfold checkEDP at h
  have hd_ok := allBelow_sound _ xs.length h (d - 1) (by omega)
  have hk_ok := allBelow_sound _ xs.length hd_ok (k - 1) (by omega)
  have hdeq : d - 1 + 1 = d := by omega
  have hkeq : k - 1 + 1 = k := by omega
  rw [hdeq, hkeq] at hk_ok
  split at hk_ok
  · exact checkEDPStep_sound xs C d k hd hk_ok
  · contradiction

/-! ## Section 2: Erdős Problem #176 `N(k, l)` Soundness, Parity & Cardinality -/

/-- General `k`-term arithmetic progression sum `∑_{j=0}^{k-1} f(a + j * d)`. -/
def apSum (f : Nat → Int) (a d : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => apSum f a d k + f (a + k * d)

/-- Erdős Problem #176 avoidance predicate: every `k`-term AP in `{1, ..., N}` has `|∑| < l`. -/
def AvoidsAP (f : Nat → Int) (N k l : Nat) : Prop :=
  ∀ a d : Nat, 1 ≤ a → 1 ≤ d → a + (k - 1) * d ≤ N → iabs (apSum f a d k) < (l : Int)

/-- **Theorem 2.1 (General AP Parity Invariant):**
    For any `±1`-valued sequence `f`, `apSum f a d k` has the same parity as `k`. -/
theorem apSum_mod2 {f : Nat → Int} (hf : IsSign f) (a d k : Nat) (ha : 1 ≤ a) :
    apSum f a d k % 2 = ((k % 2 : Nat) : Int) := by
  induction k with
  | zero =>
    simp only [apSum]
    omega
  | succ k ih =>
    simp only [apSum]
    have hsign : f (a + k * d) = 1 ∨ f (a + k * d) = -1 := hf (a + k * d) (by omega)
    rcases hsign with h1 | hm1
    · rw [h1]; omega
    · rw [hm1]; omega

/-- **Theorem 2.2 (Erdős #176 Parity Reduction Theorem):**
    If `f` is `±1`-valued and `k % 2 ≠ l % 2`, then `AvoidsAP f N k l ↔ AvoidsAP f N k (l + 1)`.
    Certifies `N(k, 2) = N(k, 1)` (even `k`), `N(k, 3) = N(k, 2)` (odd `k`),
    `N(k, 3) = N(k, 4)` (even `k`), and `N(k, 4) = N(k, 5)` (odd `k`). -/
theorem apSum_parity_reduction {f : Nat → Int} {N k l : Nat}
    (hf : IsSign f) (hpar : k % 2 ≠ l % 2) :
    AvoidsAP f N k l ↔ AvoidsAP f N k (l + 1) := by
  constructor
  · intro h a d ha hd hbound
    have hlt := h a d ha hd hbound
    omega
  · intro h a d ha hd hbound
    have hlt := h a d ha hd hbound
    have hmod := apSum_mod2 hf a d k ha
    rw [iabs_lt_iff] at hlt ⊢
    omega

/-- Pure-`Nat` count of `+1` entries in `a, a + d, ..., a + (k - 1) * d` (fast kernel `rfl`). -/
def apPlusBool (xs : List Bool) (a d : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => apPlusBool xs a d k + boolNat (listGetBool xs (a + k * d - 1))

theorem apSum_ofList_eq (xs : List Bool) (a d : Nat) (ha : 1 ≤ a) :
    ∀ k : Nat, apSum (ofList xs) a d k = 2 * (apPlusBool xs a d k : Int) - (k : Int) := by
  intro k
  induction k with
  | zero =>
    simp only [apSum, apPlusBool]
    omega
  | succ k ih =>
    simp only [apSum, apPlusBool]
    have hpos : 1 ≤ a + k * d := by omega
    rw [ofList_of_pos xs hpos]
    cases listGetBool xs (a + k * d - 1) <;> simp only [boolSign, boolNat] <;> omega

def checkAPStep (xs : List Bool) (a d k l : Nat) : Bool :=
  let p := apPlusBool xs a d k
  decide (k < 2 * p + l) && decide (2 * p < k + l)

theorem checkAPStep_sound (xs : List Bool) (a d k l : Nat) (ha : 1 ≤ a)
    (h : checkAPStep xs a d k l = true) :
    iabs (apSum (ofList xs) a d k) < (l : Int) := by
  unfold checkAPStep at h
  dsimp only at h
  have hsplit := bool_and_eq_true h
  have hlo : k < 2 * apPlusBool xs a d k + l := decide_eq_true_iff.mp hsplit.1
  have hhi : 2 * apPlusBool xs a d k < k + l := decide_eq_true_iff.mp hsplit.2
  have heq := apSum_ofList_eq xs a d ha k
  rw [heq, iabs_lt_iff]
  omega

/-- Executable exact checker for Erdős #176 `AvoidsAP (ofList xs) xs.length k l`. -/
def checkAvoidsAP (xs : List Bool) (k l : Nat) : Bool :=
  match k with
  | 0 => if xs.length = 0 then true else decide (0 < l)
  | 1 => allBelow (fun a0 => checkAPStep xs (a0 + 1) 1 1 l) xs.length
  | m + 2 =>
    allBelow (fun d0 =>
      allBelow (fun a0 =>
        checkAPStep xs (a0 + 1) (d0 + 1) (m + 2) l)
        (xs.length - (m + 1) * (d0 + 1))) xs.length

/-- **Theorem 2.3 (Soundness of Executable Erdős #176 Checker):**
    If `checkAvoidsAP xs k l = true`, then `AvoidsAP (ofList xs) xs.length k l`. -/
theorem checkAvoidsAP_sound (xs : List Bool) (k l : Nat)
    (h : checkAvoidsAP xs k l = true) :
    AvoidsAP (ofList xs) xs.length k l := by
  intro a d ha hd hbound
  cases k with
  | zero =>
    simp only [checkAvoidsAP] at h
    split at h
    · omega
    · have hl : 0 < l := decide_eq_true_iff.mp h
      simp only [apSum]
      unfold iabs; split <;> omega
  | succ k1 =>
    cases k1 with
    | zero =>
      simp only [checkAvoidsAP] at h
      change a + 0 * d ≤ xs.length at hbound
      rw [Nat.zero_mul] at hbound
      have ha_ok := allBelow_sound _ xs.length h (a - 1) (by omega)
      have haeq : a - 1 + 1 = a := by omega
      rw [haeq] at ha_ok
      have h1 := checkAPStep_sound xs a 1 1 l ha ha_ok
      change iabs (apSum (ofList xs) a d 1) < (l : Int)
      have hsame : apSum (ofList xs) a d 1 = apSum (ofList xs) a 1 1 := by
        simp only [apSum, Nat.zero_mul]
      rw [hsame]
      exact h1
    | succ m =>
      simp only [checkAvoidsAP] at h
      change a + (m + 1) * d ≤ xs.length at hbound
      have hd_lt : d < xs.length := by
        have h1 : 1 * d ≤ (m + 1) * d := Nat.mul_le_mul_right d (by omega)
        rw [Nat.mul_comm 1 d, Nat.mul_one] at h1
        omega
      have hd_ok := allBelow_sound _ xs.length h (d - 1) (by omega)
      have hdeq : d - 1 + 1 = d := by omega
      rw [hdeq] at hd_ok
      have ha_lt : a - 1 < xs.length - (m + 1) * d := by omega
      have ha_ok := allBelow_sound _ (xs.length - (m + 1) * d) hd_ok (a - 1) ha_lt
      have haeq : a - 1 + 1 = a := by omega
      rw [haeq] at ha_ok
      change iabs (apSum (ofList xs) a d (m + 2)) < (l : Int)
      exact checkAPStep_sound xs a d (m + 2) l ha ha_ok

/-- Count of `+1` entries in the `k`-term AP `a, a + d, ..., a + (k - 1) * d`. -/
def countPlus (f : Nat → Int) (a d : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => countPlus f a d k + if f (a + k * d) = 1 then 1 else 0

/-- Count of `-1` entries in the `k`-term AP `a, a + d, ..., a + (k - 1) * d`. -/
def countMinus (f : Nat → Int) (a d : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => countMinus f a d k + if f (a + k * d) = -1 then 1 else 0

theorem countPlus_add_countMinus {f : Nat → Int} (hf : IsSign f) (a d k : Nat) (ha : 1 ≤ a) :
    countPlus f a d k + countMinus f a d k = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [countPlus, countMinus]
    have hsign : f (a + k * d) = 1 ∨ f (a + k * d) = -1 := hf (a + k * d) (by omega)
    rcases hsign with h1 | hm1
    · rw [h1]; split <;> split <;> omega
    · rw [hm1]; split <;> split <;> omega

theorem apSum_eq_countPlus_sub_countMinus {f : Nat → Int} (hf : IsSign f) (a d k : Nat) (ha : 1 ≤ a) :
    apSum f a d k = (countPlus f a d k : Int) - (countMinus f a d k : Int) := by
  induction k with
  | zero =>
    simp only [apSum, countPlus, countMinus]
    omega
  | succ k ih =>
    simp only [apSum, countPlus, countMinus]
    have hsign : f (a + k * d) = 1 ∨ f (a + k * d) = -1 := hf (a + k * d) (by omega)
    rcases hsign with h1 | hm1
    · rw [h1]; split <;> split <;> omega
    · rw [hm1]; split <;> split <;> omega

/-- **Theorem 2.4 (Exact Cardinality Bound for Sinz & Totalizer CNF Encoders):**
    For any `±1`-valued sequence `f` and `l ≥ 1`,
    `|apSum f a d k| < l ↔ countPlus ≤ (k + l - 1) / 2 ∧ countMinus ≤ (k + l - 1) / 2`. -/
theorem avoids_implies_maxSame {f : Nat → Int} (hf : IsSign f)
    {a d k l : Nat} (ha : 1 ≤ a) (hl : 1 ≤ l) :
    iabs (apSum f a d k) < (l : Int) ↔
      countPlus f a d k ≤ (k + l - 1) / 2 ∧ countMinus f a d k ≤ (k + l - 1) / 2 := by
  have hsum := countPlus_add_countMinus hf a d k ha
  have hdiff := apSum_eq_countPlus_sub_countMinus hf a d k ha
  rw [hdiff, iabs_lt_iff]
  constructor <;> intro h <;> omega

/-- **Corollary 2.5:** Full equivalence lifting `avoids_implies_maxSame` to `AvoidsAP f N k l`. -/
theorem avoidsAP_iff_maxSame {f : Nat → Int} {N k l : Nat}
    (hf : IsSign f) (hl : 1 ≤ l) :
    AvoidsAP f N k l ↔
      ∀ a d : Nat, 1 ≤ a → 1 ≤ d → a + (k - 1) * d ≤ N →
        countPlus f a d k ≤ (k + l - 1) / 2 ∧ countMinus f a d k ≤ (k + l - 1) / 2 := by
  unfold AvoidsAP
  constructor
  · intro h a d ha hd hbound
    exact (avoids_implies_maxSame hf ha hl).mp (h a d ha hd hbound)
  · intro h a d ha hd hbound
    exact (avoids_implies_maxSame hf ha hl).mpr (h a d ha hd hbound)

/-! ## Section 3: Concrete Kernel-Verified Lower-Bound Witness Theorems (pure `rfl`) -/

def witnessN32 : List Bool :=
  [true, true, false, false, true, true, false, false]

/-- Verified lower bound `N(3, 2) ≥ 9` via length-8 witness (pure kernel `rfl`). -/
theorem witness_N_3_2_ge_9 :
    ∃ f : Nat → Int, IsSign f ∧ AvoidsAP f 8 3 2 :=
  ⟨ofList witnessN32, ofList_isSign witnessN32,
    checkAvoidsAP_sound witnessN32 3 2 rfl⟩

def witnessN52 : List Bool :=
  [true, true, true, false, false, true, true, true, false, false,
   true, true, true, false, false, false, true, true, false, false, false]

/-- Verified lower bound `N(5, 2) ≥ 22` via length-21 witness (pure kernel `rfl`). -/
theorem witness_N_5_2_ge_22 :
    ∃ f : Nat → Int, IsSign f ∧ AvoidsAP f 21 5 2 :=
  ⟨ofList witnessN52, ofList_isSign witnessN52,
    checkAvoidsAP_sound witnessN52 5 2 rfl⟩

def witnessN44 : List Bool :=
  [true, false, true, false, false, false, true, true, true, false,
   true, true, false, true, false, false, false, true, true, true,
   false, true, false, false, true, false, false, false, true, true,
   true, false, true, true]

/-- Verified lower bound `N(4, 4) ≥ 35` via length-34 witness (pure kernel `rfl`). -/
theorem witness_N_4_4_ge_35 :
    ∃ f : Nat → Int, IsSign f ∧ AvoidsAP f 34 4 4 :=
  ⟨ofList witnessN44, ofList_isSign witnessN44,
    checkAvoidsAP_sound witnessN44 4 4 rfl⟩

def witnessEDP1 : List Bool :=
  [true, false, false, true, false, true, true, false, false, true, true]

/-- Verified lower bound `EDP C = 1 ≥ 11` via length-11 witness (pure kernel `rfl`). -/
theorem witness_EDP_C1_ge_11 :
    ∃ f : Nat → Int, IsSign f ∧ HasDiscrepancyAtMost f 11 1 :=
  ⟨ofList witnessEDP1, ofList_isSign witnessEDP1,
    checkEDP_sound witnessEDP1 1 rfl⟩

/-! ## Section 4: Symmetry Breaking & Cube-Tree Soundness Extensions (`x_1 = +1` Symmetry & Adaptive `SplitTree`) -/

theorem apSum_neg (f : Nat → Int) (a d : Nat) :
    ∀ k : Nat, apSum (fun n => -f n) a d k = -apSum f a d k
  | 0 => by simp only [apSum]; omega
  | k + 1 => by
    simp only [apSum]
    rw [apSum_neg f a d k]
    omega

theorem isSign_neg {f : Nat → Int} (hf : IsSign f) : IsSign (fun n => -f n) := by
  intro n hn
  dsimp only
  rcases hf n hn with h1 | hm1
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

/-- **Theorem 4.1 (Global Sign-Flip Symmetry of `AvoidsAP`):**
    Negating every entry of `f` preserves `AvoidsAP f N k l`. -/
theorem avoidsAP_neg_symm {f : Nat → Int} {N k l : Nat}
    (h : AvoidsAP f N k l) :
    AvoidsAP (fun n => -f n) N k l := by
  intro a d ha hd hbound
  rw [apSum_neg, iabs_neg]
  exact h a d ha hd hbound

/-- **Theorem 4.2 (Soundness of `x_1 = +1` Symmetry Breaking):**
    If any `±1`-valued avoiding coloring exists on `{1, ..., N}`, then one with `f 1 = 1` exists. -/
theorem exists_avoidsAP_with_one_pos {N k l : Nat}
    (h : ∃ f : Nat → Int, IsSign f ∧ AvoidsAP f N k l) :
    ∃ f : Nat → Int, IsSign f ∧ f 1 = 1 ∧ AvoidsAP f N k l := by
  rcases h with ⟨f, hf, hav⟩
  rcases hf 1 (by omega) with h1 | hm1
  · exact ⟨f, hf, h1, hav⟩
  · exact ⟨fun n => -f n, isSign_neg hf, by dsimp only; omega, avoidsAP_neg_symm hav⟩

/-- **Corollary 4.3 (UNSAT Transfer under `x_1 = +1`):**
    Refuting all `±1`-valued sequences with `f 1 = 1` refutes ALL `±1`-valued sequences. -/
theorem no_avoidsAP_of_no_one_pos {N k l : Nat}
    (h : ∀ f : Nat → Int, IsSign f → f 1 = 1 → ¬ AvoidsAP f N k l) :
    ¬ ∃ f : Nat → Int, IsSign f ∧ AvoidsAP f N k l := by
  intro hex
  rcases exists_avoidsAP_with_one_pos hex with ⟨f, hf, h1, hav⟩
  exact h f hf h1 hav

/-- Recursive binary cube-and-conquer split tree covering both a fixed root partition
    (e.g., `{0, 1}^12`) and arbitrary adaptive recursive sub-splitting at heavy-tail leaves. -/
inductive SplitTree where
  | leaf (assums : List (Nat × Bool)) : SplitTree
  | branch (v : Nat) (lo hi : SplitTree) : SplitTree

/-- Truth assignment `tau : Nat → Bool` satisfies every literal `(v, b)` in `assums`. -/
def SatisfiesAssums (tau : Nat → Bool) : List (Nat × Bool) → Prop
  | [] => True
  | (v, b) :: rest => tau v = b ∧ SatisfiesAssums tau rest

theorem satisfiesAssums_of_mem {tau : Nat → Bool} {v : Nat} {b : Bool} :
    ∀ {xs : List (Nat × Bool)}, (v, b) ∈ xs → SatisfiesAssums tau xs → tau v = b
  | [], hmem, _ => by cases hmem
  | (_, _) :: _, hmem, ⟨hhead, htail⟩ => by
    cases hmem with
    | head _ => exact hhead
    | tail _ hsub => exact satisfiesAssums_of_mem hsub htail

/-- If every literal in `assums` appears in branch context `ctx` (in any order, e.g. `ctx.reverse`),
    then `SatisfiesAssums tau ctx` implies `SatisfiesAssums tau assums`. -/
theorem satisfiesAssums_of_subset {tau : Nat → Bool} {ctx : List (Nat × Bool)} :
    ∀ {assums : List (Nat × Bool)},
      (∀ p, p ∈ assums → p ∈ ctx) →
      SatisfiesAssums tau ctx →
      SatisfiesAssums tau assums
  | [], _, _ => trivial
  | (v, b) :: _, hsub, hctx =>
    ⟨satisfiesAssums_of_mem (hsub (v, b) (List.Mem.head _)) hctx,
     satisfiesAssums_of_subset (fun p hp => hsub p (List.Mem.tail _ hp)) hctx⟩

/-- Path-consistent leaf-refutation predicate under accumulated branch context `ctx`:
    every leaf's stored `assums` is entailed by `ctx` and refutes `P`. -/
def AllLeavesRefuteUnder (P : (Nat → Bool) → Prop) (ctx : List (Nat × Bool)) : SplitTree → Prop
  | SplitTree.leaf assums =>
      (∀ tau : Nat → Bool, SatisfiesAssums tau ctx → SatisfiesAssums tau assums) ∧
      (∀ tau : Nat → Bool, SatisfiesAssums tau assums → ¬ P tau)
  | SplitTree.branch v lo hi =>
      AllLeavesRefuteUnder P ((v, false) :: ctx) lo ∧
      AllLeavesRefuteUnder P ((v, true) :: ctx) hi

/-- Root-level `AllLeavesRefute` predicate starting from empty root assumptions `[]`. -/
def AllLeavesRefute (P : (Nat → Bool) → Prop) (t : SplitTree) : Prop :=
  AllLeavesRefuteUnder P [] t

theorem SplitTree.unsat_of_allLeavesRefuteUnder
    {P : (Nat → Bool) → Prop} :
    ∀ (t : SplitTree) (ctx : List (Nat × Bool)),
      AllLeavesRefuteUnder P ctx t →
      ∀ tau : Nat → Bool, SatisfiesAssums tau ctx → ¬ P tau
  | SplitTree.leaf _, _, ⟨himpl, hrefute⟩, tau, hctx =>
      hrefute tau (himpl tau hctx)
  | SplitTree.branch v lo hi, ctx, ⟨hlo, hhi⟩, tau, hctx =>
      match htv : tau v with
      | false => SplitTree.unsat_of_allLeavesRefuteUnder lo ((v, false) :: ctx) hlo tau ⟨htv, hctx⟩
      | true  => SplitTree.unsat_of_allLeavesRefuteUnder hi ((v, true) :: ctx) hhi tau ⟨htv, hctx⟩

/-- **Theorem 4.4 (Adaptive Cube-and-Conquer Partition Soundness):**
    If every leaf of a `SplitTree` `t` (with root `assums = []`) refutes `P`,
    then NO truth assignment `tau : Nat → Bool` satisfies `P`.
    Formally certifies BOTH the `{0, 1}^12` root partition AND arbitrary recursive sub-splitting. -/
theorem SplitTree.unsat_of_all_leaves_unsat
    {P : (Nat → Bool) → Prop} {t : SplitTree}
    (h : AllLeavesRefute P t) :
    ∀ tau : Nat → Bool, ¬ P tau :=
  fun tau => SplitTree.unsat_of_allLeavesRefuteUnder t [] h tau trivial

/-- Convert any `±1` function `f : Nat → Int` into a Boolean assignment `tau : Nat → Bool`. -/
def signToBool (f : Nat → Int) (n : Nat) : Bool :=
  decide (f n = 1)

theorem boolSign_signToBool {f : Nat → Int} (hf : IsSign f) {n : Nat} (hn : 1 ≤ n) :
    boolSign (signToBool f n) = f n := by
  unfold signToBool
  rcases hf n hn with h1 | hm1
  · rw [h1]; rfl
  · rw [hm1]; rfl

theorem apSum_congr_pos {f g : Nat → Int} (hfg : ∀ n : Nat, 1 ≤ n → f n = g n)
    (a d : Nat) (ha : 1 ≤ a) :
    ∀ k : Nat, apSum f a d k = apSum g a d k
  | 0 => rfl
  | k + 1 => by
    simp only [apSum]
    rw [apSum_congr_pos hfg a d ha k, hfg (a + k * d) (by omega)]

/-- **Corollary 4.5 (End-to-End Wave-2B Soundness Theorem):**
    Combining `exists_avoidsAP_with_one_pos` (`x_1 = +1` symmetry breaking) and
    `SplitTree.unsat_of_all_leaves_unsat` (complete adaptive cube-and-conquer tree):
    if every leaf of `t` refutes `tau 1 = true ∧ AvoidsAP (fun n => boolSign (tau n)) N k l`,
    then NO avoiding `±1`-valued coloring exists on `{1, ..., N}` (i.e., `N(k, l) ≤ N`). -/
theorem SplitTree.no_avoidsAP_of_all_leaves_unsat
    {N k l : Nat} {t : SplitTree}
    (h : AllLeavesRefute (fun tau => tau 1 = true ∧ AvoidsAP (fun n => boolSign (tau n)) N k l) t) :
    ¬ ∃ f : Nat → Int, IsSign f ∧ AvoidsAP f N k l := by
  apply no_avoidsAP_of_no_one_pos
  intro f hf h1 hav
  have htau := SplitTree.unsat_of_all_leaves_unsat h (signToBool f)
  apply htau
  refine ⟨?_, ?_⟩
  · unfold signToBool
    rw [h1]
    rfl
  · intro a d ha hd hbound
    have heq : apSum (fun n => boolSign (signToBool f n)) a d k = apSum f a d k :=
      apSum_congr_pos (fun n hn => boolSign_signToBool hf hn) a d ha k
    rw [heq]
    exact hav a d ha hd hbound


-- ============================================================================
-- Section 6: Semantic-Fidelity Bridge to FormalConjectures/ErdosProblems/176.lean
-- (Pinned commit 747e8ae5, SHA-256 28db756abd72eb81464e7439f4e727866860f6be0976ee8f55323cbb03c814e6)
-- ============================================================================

theorem iabs_eq_natAbs (z : Int) : iabs z = Int.ofNat z.natAbs := by
  unfold iabs
  cases z with
  | ofNat n => simp
  | negSucc n => simp

/-- Integer-level mirror of `Erdos176.ForcesDiscrepancy` from
`FormalConjectures/ErdosProblems/176.lean` (commit `747e8ae5`):
every ±1 colouring of `{1,...,N}` admits a k-term AP `a + i*d` (d > 0, 1 <= a,
a + (k-1)*d <= N) with `|sum| >= l`. -/
def ForcesDiscrepancyInt (k l N : Nat) : Prop :=
  ∀ f : Nat → Int, (∀ n, 1 ≤ n → n ≤ N → f n = 1 ∨ f n = -1) →
    ∃ a d : Nat, 0 < d ∧ 1 ≤ a ∧ a + (k - 1) * d ≤ N ∧
      (l : Int) ≤ Int.ofNat (apSum f a d k).natAbs

/-- Exact equivalence between `ForcesDiscrepancyInt` and non-existence of an
`AvoidsAP` colouring on `{1,...,N}`. -/
theorem forcesDiscrepancyInt_iff_no_avoidsAP (k l N : Nat) :
    ForcesDiscrepancyInt k l N ↔
      ∀ f : Nat → Int, (∀ n, 1 ≤ n → n ≤ N → f n = 1 ∨ f n = -1) → ¬ AvoidsAP f N k l := by
  constructor
  · intro hF f hpm hAv
    obtain ⟨a, d, hd, ha, hbound, hge⟩ := hF f hpm
    have hlt := hAv a d ha hd hbound
    rw [iabs_eq_natAbs] at hlt
    omega
  · intro hNo f hpm
    have hnot : ¬ AvoidsAP f N k l := hNo f hpm
    apply Classical.byContradiction
    intro hne
    apply hnot
    intro a d ha hd hbound
    rw [iabs_eq_natAbs]
    have hnotge : ¬ ((l : Int) ≤ Int.ofNat (apSum f a d k).natAbs) := by
      intro hge
      exact hne ⟨a, d, hd, ha, hbound, hge⟩
    omega

theorem apSum_congr_on_range {f g : Nat → Int} {a d k N : Nat}
    (ha : 1 ≤ a) (hbound : a + (k - 1) * d ≤ N)
    (heq : ∀ n, 1 ≤ n → n ≤ N → f n = g n) :
    apSum f a d k = apSum g a d k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [apSum]
    simp only [Nat.add_sub_cancel] at hbound
    have hlast : f (a + k * d) = g (a + k * d) := heq (a + k * d) (by omega) (by omega)
    have hprev : a + (k - 1) * d ≤ N := by
      have hle : (k - 1) * d ≤ k * d := Nat.mul_le_mul_right d (by omega)
      omega
    rw [ih hprev, hlast]

/-- Parity invariance lifted directly to `ForcesDiscrepancyInt`:
when `k` and `l` have opposite parity (`k % 2 ≠ l % 2`),
`ForcesDiscrepancyInt k l N ↔ ForcesDiscrepancyInt k (l + 1) N`. -/
theorem forcesDiscrepancyInt_parity_eq (k l N : Nat) (hpar : k % 2 ≠ l % 2) :
    ForcesDiscrepancyInt k l N ↔ ForcesDiscrepancyInt k (l + 1) N := by
  rw [forcesDiscrepancyInt_iff_no_avoidsAP, forcesDiscrepancyInt_iff_no_avoidsAP]
  have extend : ∀ (f : Nat → Int), (∀ n, 1 ≤ n → n ≤ N → f n = 1 ∨ f n = -1) →
      ∃ g : Nat → Int, IsSign g ∧ (∀ n, 1 ≤ n → n ≤ N → f n = g n) := by
    intro f hpm
    refine ⟨fun n => if n ≤ N then f n else 1, ?_, ?_⟩
    · intro n hn
      by_cases hle : n ≤ N
      · simp [hle]; exact hpm n hn hle
      · simp [hle]
    · intro n _ hle
      simp [hle]
  have avoids_congr : ∀ (f g : Nat → Int) (m : Nat),
      (∀ n, 1 ≤ n → n ≤ N → f n = g n) → (AvoidsAP f N k m ↔ AvoidsAP g N k m) := by
    intro f g m heq
    constructor <;> intro h a d ha hd hb <;> have hh := h a d ha hd hb
    · rwa [← apSum_congr_on_range ha hb heq]
    · rwa [apSum_congr_on_range ha hb heq]
  constructor
  · intro h f hpm hAv
    obtain ⟨g, hg, heq⟩ := extend f hpm
    have hAvG : AvoidsAP g N k (l + 1) := (avoids_congr f g (l + 1) heq).mp hAv
    have hAvGl : AvoidsAP g N k l := (apSum_parity_reduction hg hpar).mpr hAvG
    exact h f hpm ((avoids_congr f g l heq).mpr hAvGl)
  · intro h f hpm hAv
    obtain ⟨g, hg, heq⟩ := extend f hpm
    have hAvG : AvoidsAP g N k l := (avoids_congr f g l heq).mp hAv
    have hAvGl1 : AvoidsAP g N k (l + 1) := (apSum_parity_reduction hg hpar).mp hAvG
    exact h f hpm ((avoids_congr f g (l + 1) heq).mpr hAvGl1)

-- Certified open table lower bounds (pure-kernel `rfl`, zero `native_decide`)
def w_N_6_4_41 : List Bool := [true, true, true, false, true, false, false, true, false, true, true, false, true, false, false, true, false, true, false, true, true, false, false, true, true, false, true, false, true, false, false, true, false, true, true, false, true, false, false, true, false]
def w_N_8_4_65 : List Bool := [true, true, false, true, false, true, false, false, false, true, false, true, true, false, true, false, true, false, false, false, true, true, true, true, false, true, false, false, false, false, true, true, true, true, true, false, false, false, false, true, false, true, true, true, true, false, false, false, true, false, true, false, true, true, false, true, false, false, false, true, false, true, false, true, true]

theorem witness_N_6_4_ge_42 : ¬ ForcesDiscrepancyInt 6 4 41 := by
  rw [forcesDiscrepancyInt_iff_no_avoidsAP]
  intro h
  have hAv : AvoidsAP (ofList w_N_6_4_41) 41 6 4 :=
    checkAvoidsAP_sound w_N_6_4_41 6 4 (by rfl)
  exact h (ofList w_N_6_4_41) (fun n hn _ => ofList_isSign w_N_6_4_41 n hn) hAv

theorem witness_N_8_4_ge_66 : ¬ ForcesDiscrepancyInt 8 4 65 := by
  rw [forcesDiscrepancyInt_iff_no_avoidsAP]
  intro h
  have hAv : AvoidsAP (ofList w_N_8_4_65) 65 8 4 :=
    checkAvoidsAP_sound w_N_8_4_65 8 4 (by rfl)
  exact h (ofList w_N_8_4_65) (fun n hn _ => ofList_isSign w_N_8_4_65 n hn) hAv

#print axioms forcesDiscrepancyInt_iff_no_avoidsAP
#print axioms forcesDiscrepancyInt_parity_eq
#print axioms witness_N_6_4_ge_42
#print axioms witness_N_8_4_ge_66

-- ============================================================================
-- Section 7: Dihedral 4x Symmetry Soundness (Arbitrary Pivot Sign-Flip + Reversal)
-- Formally certifies BOTH x_p = +1 (midpoint pivot) AND reversal lex-leader
-- (x_u = +1 ∨ x_v = -1) for any symmetric pair u < v, u + v = N + 1 (e.g.
-- N = 145, p = 73, u = 72, v = 74) and connects directly to ForcesDiscrepancyInt.
-- ============================================================================

/-- **Theorem 7.1 (Arbitrary-Pivot Sign-Flip Symmetry):**
    Generalizes `x_1 = +1` to any pivot `p` with `1 ≤ p ≤ N`: if `IsSign f` and
    `AvoidsAP f N k l`, then there exists `g` with `IsSign g`, `g p = 1`, and `AvoidsAP g N k l`. -/
theorem avoidsAP_neg_pivot {N k l p : Nat} (hp1 : 1 ≤ p) (_hpN : p ≤ N)
    {f : Nat → Int} (hf : IsSign f) (hav : AvoidsAP f N k l) :
    ∃ g : Nat → Int, IsSign g ∧ g p = 1 ∧ AvoidsAP g N k l := by
  rcases hf p hp1 with h1 | hm1
  · exact ⟨f, hf, h1, hav⟩
  · exact ⟨fun n => -f n, isSign_neg hf, by dsimp only; omega, avoidsAP_neg_symm hav⟩

/-- Reversal (reflection `n ↦ N + 1 - n`) on `{1, ..., N}`, defaulting to `+1` outside. -/
def revFun (N : Nat) (f : Nat → Int) (n : Nat) : Int :=
  if 1 ≤ n ∧ n ≤ N then f (N + 1 - n) else 1

theorem isSign_revFun {N : Nat} {f : Nat → Int} (hf : IsSign f) :
    IsSign (revFun N f) := by
  intro n _
  unfold revFun
  split
  · rename_i h
    exact hf (N + 1 - n) (by omega)
  · exact Or.inl rfl

theorem revFun_of_mem {N : Nat} {f : Nat → Int} {n : Nat} (h1 : 1 ≤ n) (hN : n ≤ N) :
    revFun N f n = f (N + 1 - n) := by
  unfold revFun
  split
  · rfl
  · omega

/-- Peeling one term from the left end of an arithmetic progression sum. -/
theorem apSum_succ_left (f : Nat → Int) (a d : Nat) :
    ∀ k : Nat, apSum f a d (k + 1) = f a + apSum f (a + d) d k
  | 0 => by
    simp only [apSum, Nat.zero_mul, Nat.add_zero]
    omega
  | k + 1 => by
    change apSum f a d (k + 1) + f (a + (k + 1) * d) =
      f a + (apSum f (a + d) d k + f (a + d + k * d))
    rw [apSum_succ_left f a d k]
    have hidx : a + d + k * d = a + (k + 1) * d := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [hidx]
    omega

theorem apSum_rev_succ {N d : Nat} {f : Nat → Int} :
    ∀ (k a : Nat), 1 ≤ a → a + k * d ≤ N →
      apSum (revFun N f) a d (k + 1) = apSum f (N + 1 - (a + k * d)) d (k + 1)
  | 0, a, ha, hb => by
    simp only [apSum, Nat.zero_mul, Nat.add_zero] at hb ⊢
    rw [revFun_of_mem ha hb]
  | k + 1, a, ha, hb => by
    have hstep : (k + 1) * d = k * d + d := by
      rw [Nat.add_mul, Nat.one_mul]
    have hb_prev : a + k * d ≤ N := by omega
    have hlast_le : a + (k + 1) * d ≤ N := hb
    have hlast_ge : 1 ≤ a + (k + 1) * d := by omega
    calc
      apSum (revFun N f) a d (k + 1 + 1)
          = apSum (revFun N f) a d (k + 1) + revFun N f (a + (k + 1) * d) := rfl
      _ = apSum f (N + 1 - (a + k * d)) d (k + 1) + f (N + 1 - (a + (k + 1) * d)) := by
            rw [apSum_rev_succ k a ha hb_prev, revFun_of_mem hlast_ge hlast_le]
      _ = f (N + 1 - (a + (k + 1) * d)) + apSum f ((N + 1 - (a + (k + 1) * d)) + d) d (k + 1) := by
            have hshift : (N + 1 - (a + (k + 1) * d)) + d = N + 1 - (a + k * d) := by omega
            rw [hshift]
            omega
      _ = apSum f (N + 1 - (a + (k + 1) * d)) d (k + 1 + 1) :=
            (apSum_succ_left f (N + 1 - (a + (k + 1) * d)) d (k + 1)).symm

/-- **Theorem 7.2 (AP Sum Reversal Identity):**
    For any `k`-term AP `(a, d)` inside `{1, ..., N}` with `1 ≤ a`, `0 < d`, `a + (k - 1) * d ≤ N`,
    `apSum (revFun N f) a d k = apSum f (N + 1 - (a + (k - 1) * d)) d k`. -/
theorem apSum_rev {N k a d : Nat} {f : Nat → Int}
    (ha : 1 ≤ a) (_hd : 0 < d) (hbound : a + (k - 1) * d ≤ N) :
    apSum (revFun N f) a d k = apSum f (N + 1 - (a + (k - 1) * d)) d k := by
  cases k with
  | zero => rfl
  | succ m =>
    simp only [Nat.add_sub_cancel] at hbound ⊢
    exact apSum_rev_succ m a ha hbound

/-- **Theorem 7.3 (Reversal Symmetry of `AvoidsAP`):**
    If `f` is `±1`-valued and avoids `k`-AP discrepancy `l` on `{1, ..., N}`,
    then so does its reflection `revFun N f`. -/
theorem avoidsAP_rev_symm {N k l : Nat} {f : Nat → Int}
    (_hf : IsSign f) (hav : AvoidsAP f N k l) :
    AvoidsAP (revFun N f) N k l := by
  intro a d ha hd hbound
  rw [apSum_rev ha hd hbound]
  have ha' : 1 ≤ N + 1 - (a + (k - 1) * d) := by omega
  have hb' : (N + 1 - (a + (k - 1) * d)) + (k - 1) * d ≤ N := by omega
  exact hav (N + 1 - (a + (k - 1) * d)) d ha' hd hb'

/-- **Theorem 7.4 (Dihedral 4× Canonicalization Soundness):**
    For ANY `N, k, l`, midpoint pivot `p` (`1 ≤ p ≤ N`, `2 * p = N + 1`), and symmetric pair
    `(u, v)` (`1 ≤ u`, `u < v`, `u + v = N + 1`, e.g. `N = 145, p = 73, u = 72, v = 74`):
    if any avoiding `±1`-coloring exists on `{1, ..., N}`, then one exists satisfying BOTH
    `g p = 1` AND `(g u = 1 ∨ g v = -1)`. -/
theorem exists_avoidsAP_dihedral_canon {N k l p u v : Nat}
    (hp1 : 1 ≤ p) (hpN : p ≤ N) (hpmid : 2 * p = N + 1)
    (hu1 : 1 ≤ u) (huv : u < v) (hsum : u + v = N + 1)
    (h : ∃ f : Nat → Int, IsSign f ∧ AvoidsAP f N k l) :
    ∃ g : Nat → Int, IsSign g ∧ AvoidsAP g N k l ∧ g p = 1 ∧ (g u = 1 ∨ g v = -1) := by
  rcases h with ⟨f, hf, hav⟩
  rcases avoidsAP_neg_pivot hp1 hpN hf hav with ⟨g1, hg1, hgp1, hav1⟩
  have huN : u ≤ N := by omega
  have hv1 : 1 ≤ v := by omega
  rcases hg1 u hu1 with hu_pos | hu_neg
  · exact ⟨g1, hg1, hav1, hgp1, Or.inl hu_pos⟩
  · rcases hg1 v hv1 with hv_pos | hv_neg
    · refine ⟨revFun N g1, isSign_revFun hg1, avoidsAP_rev_symm hg1 hav1, ?_, Or.inl ?_⟩
      · rw [revFun_of_mem hp1 hpN]
        have hpeq : N + 1 - p = p := by omega
        rw [hpeq]
        exact hgp1
      · rw [revFun_of_mem hu1 huN]
        have hueq : N + 1 - u = v := by omega
        rw [hueq]
        exact hv_pos
    · exact ⟨g1, hg1, hav1, hgp1, Or.inr hv_neg⟩

/-- **Theorem 7.5 (Dihedral Contrapositive Directly to `ForcesDiscrepancyInt`):**
    Refuting all `±1`-colorings satisfying `g p = 1` and `(g u = 1 ∨ g v = -1)`
    proves `ForcesDiscrepancyInt k l N` (every `±1`-coloring of `{1, ..., N}` forces
    a `k`-term AP with `|sum| ≥ l`). -/
theorem no_avoidsAP_of_no_dihedral_canon {N k l p u v : Nat}
    (hp1 : 1 ≤ p) (hpN : p ≤ N) (hpmid : 2 * p = N + 1)
    (hu1 : 1 ≤ u) (huv : u < v) (hsum : u + v = N + 1)
    (h : ∀ g : Nat → Int, IsSign g → g p = 1 → (g u = 1 ∨ g v = -1) → ¬ AvoidsAP g N k l) :
    ForcesDiscrepancyInt k l N := by
  rw [forcesDiscrepancyInt_iff_no_avoidsAP]
  intro f hpm hAv
  let f' : Nat → Int := fun n => if n ≤ N then f n else 1
  have hf'_sign : IsSign f' := by
    intro n hn
    dsimp only [f']
    by_cases hle : n ≤ N
    · simp only [hle, ite_true]; exact hpm n hn hle
    · simp [hle]
  have hf'_eq : ∀ n, 1 ≤ n → n ≤ N → f n = f' n := by
    intro n _ hle
    dsimp only [f']
    simp only [hle, ite_true]
  have hf'_av : AvoidsAP f' N k l := by
    intro a d ha hd hb
    rw [← apSum_congr_on_range ha hb hf'_eq]
    exact hAv a d ha hd hb
  rcases exists_avoidsAP_dihedral_canon hp1 hpN hpmid hu1 huv hsum ⟨f', hf'_sign, hf'_av⟩ with
    ⟨g, hg, havG, hgp, hguv⟩
  exact h g hg hgp hguv havG

/-- **Corollary 7.6 (End-to-End Dihedral + `SplitTree` Soundness):**
    If every leaf of a complete binary `SplitTree` `t` refutes
    `tau p = true ∧ (tau u = true ∨ tau v = false) ∧ AvoidsAP (fun n => boolSign (tau n)) N k l`,
    then `ForcesDiscrepancyInt k l N` holds unconditionally. -/
theorem SplitTree.forcesDiscrepancyInt_of_dihedral_leaves
    {N k l p u v : Nat} {t : SplitTree}
    (hp1 : 1 ≤ p) (hpN : p ≤ N) (hpmid : 2 * p = N + 1)
    (hu1 : 1 ≤ u) (huv : u < v) (hsum : u + v = N + 1)
    (h : AllLeavesRefute
      (fun tau => tau p = true ∧ (tau u = true ∨ tau v = false) ∧
        AvoidsAP (fun n => boolSign (tau n)) N k l) t) :
    ForcesDiscrepancyInt k l N := by
  apply no_avoidsAP_of_no_dihedral_canon hp1 hpN hpmid hu1 huv hsum
  intro g hg hgp hguv hav
  have htau := SplitTree.unsat_of_all_leaves_unsat h (signToBool g)
  apply htau
  refine ⟨?_, ?_, ?_⟩
  · unfold signToBool; rw [hgp]; rfl
  · rcases hguv with hu_pos | hv_neg
    · exact Or.inl (by unfold signToBool; rw [hu_pos]; rfl)
    · exact Or.inr (by unfold signToBool; rw [hv_neg]; rfl)
  · intro a d ha hd hbound
    have heq : apSum (fun n => boolSign (signToBool g n)) a d k = apSum g a d k :=
      apSum_congr_pos (fun n hn => boolSign_signToBool hg hn) a d ha k
    rw [heq]
    exact hav a d ha hd hbound

/-- **Corollary 7.7 (Concrete `N(12, 4) = 145` Dihedral CnC Certificate Bridge):**
    Specializes Corollary 7.6 to `N = 145, k = 12, l = 4, p = 73, u = 72, v = 74`. -/
theorem N12_4_dihedral_cert_sound {t : SplitTree}
    (h : AllLeavesRefute
      (fun tau => tau 73 = true ∧ (tau 72 = true ∨ tau 74 = false) ∧
        AvoidsAP (fun n => boolSign (tau n)) 145 12 4) t) :
    ForcesDiscrepancyInt 12 4 145 :=
  SplitTree.forcesDiscrepancyInt_of_dihedral_leaves
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h

end DiscrepancyCertCore

#print axioms DiscrepancyCertCore.avoidsAP_neg_pivot
#print axioms DiscrepancyCertCore.isSign_revFun
#print axioms DiscrepancyCertCore.apSum_succ_left
#print axioms DiscrepancyCertCore.apSum_rev
#print axioms DiscrepancyCertCore.avoidsAP_rev_symm
#print axioms DiscrepancyCertCore.exists_avoidsAP_dihedral_canon
#print axioms DiscrepancyCertCore.no_avoidsAP_of_no_dihedral_canon
#print axioms DiscrepancyCertCore.SplitTree.forcesDiscrepancyInt_of_dihedral_leaves
#print axioms DiscrepancyCertCore.N12_4_dihedral_cert_sound

#print axioms DiscrepancyCertCore.edpSum_mod2
#print axioms DiscrepancyCertCore.edp_odd_parity_extension
#print axioms DiscrepancyCertCore.cm_discrepancy_reduction
#print axioms DiscrepancyCertCore.cm_hasDiscrepancyAtMost_of_d1
#print axioms DiscrepancyCertCore.checkEDP_sound
#print axioms DiscrepancyCertCore.apSum_mod2
#print axioms DiscrepancyCertCore.apSum_parity_reduction
#print axioms DiscrepancyCertCore.checkAvoidsAP_sound
#print axioms DiscrepancyCertCore.avoids_implies_maxSame
#print axioms DiscrepancyCertCore.avoidsAP_iff_maxSame
#print axioms DiscrepancyCertCore.witness_N_3_2_ge_9
#print axioms DiscrepancyCertCore.witness_N_5_2_ge_22
#print axioms DiscrepancyCertCore.witness_N_4_4_ge_35
#print axioms DiscrepancyCertCore.witness_EDP_C1_ge_11
#print axioms DiscrepancyCertCore.avoidsAP_neg_symm
#print axioms DiscrepancyCertCore.exists_avoidsAP_with_one_pos
#print axioms DiscrepancyCertCore.no_avoidsAP_of_no_one_pos
#print axioms DiscrepancyCertCore.satisfiesAssums_of_subset
#print axioms DiscrepancyCertCore.SplitTree.unsat_of_all_leaves_unsat
#print axioms DiscrepancyCertCore.SplitTree.no_avoidsAP_of_all_leaves_unsat
