import Mathlib

/-!
# The sign in Campbell–Currie–Rampersad's equation (11) for Thue–Morse

J. M. Campbell, J. Currie, N. Rampersad, *Reduced complexities for sequences over finite alphabets*,
arXiv:2509.16034, Section 3: for the reduced abelian complexity ρ of the Thue–Morse word,
|ρ(4n+2) − ρ(4n)| ∈ {0, 1}, "but it is unclear how the sign of ρ(4n+2) − ρ(4n) could be evaluated in an
explicit way for the nonzero case, and we leave this as an open problem."

We prove `rho_sign`: for n ≥ 1,  ρ(4n+2) − ρ(4n) = (hi n mod 2) − (lo n mod 2),
where (lo n, hi n) = `lh n` is given by an explicit recursion, and `alternations_eq_Icc` shows
lo n, hi n are the least and greatest number of letter changes in a Thue–Morse factor with n+1 letters.

Author: Claude Opus 5.5 (claude-opus-5-5), directed by GitHub user alchemist2014, 2026-11-29.
-/

namespace ThueMorseSign

/-- The Thue–Morse word, indexed from 0: parity of the binary digit sum. -/
def tm : ℕ → Bool
  | 0 => false
  | (n + 1) => if h : (n + 1) % 2 = 0 then tm ((n + 1) / 2) else !tm ((n + 1) / 2)
decreasing_by all_goals omega

lemma tm_zero : tm 0 = false := by rw [tm]

lemma tm_two_mul (n : ℕ) : tm (2 * n) = tm n := by
  rcases n with _ | n
  · simp [tm_zero]
  · rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, tm]
    rw [dif_pos (by omega), show (2 * n + 1 + 1) / 2 = n + 1 by omega]

lemma tm_two_mul_add_one (n : ℕ) : tm (2 * n + 1) = !tm n := by
  rw [tm, dif_neg (by omega), show (2 * n + 1) / 2 = n by omega]

/-- Thue–Morse in terms of binary digits (faithfulness check). -/
lemma tm_eq_digits (n : ℕ) : tm n = decide ((Nat.digits 2 n).sum % 2 = 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rcases k with _ | k
      · simp [tm_zero]
      · rw [tm_two_mul, ih (k + 1) (by omega),
          Nat.digits_def' (show 1 < 2 by norm_num) (show 0 < 2 * (k + 1) by omega)]
        have e1 : 2 * (k + 1) % 2 = 0 := by omega
        have e2 : 2 * (k + 1) / 2 = k + 1 := by omega
        rw [e1, e2, List.sum_cons, zero_add]
    · rw [tm_two_mul_add_one, ih k (by omega),
        Nat.digits_def' (show 1 < 2 by norm_num) (show 0 < 2 * k + 1 by omega)]
      have e1 : (2 * k + 1) % 2 = 1 := by omega
      have e2 : (2 * k + 1) / 2 = k := by omega
      rw [e1, e2, List.sum_cons]
      generalize (Nat.digits 2 k).sum = S
      rcases Nat.mod_two_eq_zero_or_one S with h | h <;> simp [h, Nat.add_mod]

/-- Letter change between positions j and j+1. -/
def d (j : ℕ) : ℕ := if tm j = tm (j + 1) then 0 else 1

lemma d_le (j : ℕ) : d j ≤ 1 := by unfold d; split_ifs <;> omega

lemma d_even (j : ℕ) : d (2 * j) = 1 := by
  unfold d; rw [tm_two_mul, tm_two_mul_add_one]; cases tm j <;> simp

lemma d_odd (j : ℕ) : d (2 * j + 1) = 1 - d j := by
  unfold d
  rw [tm_two_mul_add_one, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, tm_two_mul]
  cases tm j <;> cases tm (j + 1) <;> simp

/-- Number of letter changes in the Thue–Morse factor of length L+1 starting at s (L edges). -/
def alt (L s : ℕ) : ℕ := ∑ i ∈ Finset.range L, d (s + i)

lemma alt_zero (s : ℕ) : alt 0 s = 0 := by simp [alt]

lemma alt_succ (L s : ℕ) : alt (L + 1) s = d s + alt L (s + 1) := by
  unfold alt; rw [Finset.sum_range_succ', add_comm]; simp [add_assoc, add_comm 1]

lemma alt_succ' (L s : ℕ) : alt (L + 1) s = alt L s + d (s + L) := by
  unfold alt; rw [Finset.sum_range_succ]

lemma alt_le (L s : ℕ) : alt L s ≤ L := by
  unfold alt
  calc ∑ i ∈ Finset.range L, d (s + i) ≤ ∑ _i ∈ Finset.range L, 1 :=
        Finset.sum_le_sum (fun i _ => d_le _)
    _ = L := by simp

/-- Window identity, even length, even start. -/
lemma alt_even_even (m s : ℕ) : alt (2 * m) (2 * s) + alt m s = 2 * m := by
  induction m generalizing s with
  | zero => simp [alt_zero]
  | succ m ih =>
    have h1 : alt (2 * (m + 1)) (2 * s) = d (2 * s) + d (2 * s + 1) + alt (2 * m) (2 * (s + 1)) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, alt_succ, alt_succ,
        show 2 * s + 1 + 1 = 2 * (s + 1) by ring]; ring
    rw [h1, alt_succ, d_even, d_odd, ← add_assoc]
    have := ih (s + 1); have := d_le s; omega

/-- Window identity, even length, odd start. -/
lemma alt_even_odd (m s : ℕ) : alt (2 * m) (2 * s + 1) + alt m s = 2 * m := by
  induction m generalizing s with
  | zero => simp [alt_zero]
  | succ m ih =>
    have h1 : alt (2 * (m + 1)) (2 * s + 1) =
        d (2 * s + 1) + d (2 * (s + 1)) + alt (2 * m) (2 * (s + 1) + 1) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, alt_succ, alt_succ,
        show 2 * s + 1 + 1 = 2 * (s + 1) by ring]; ring
    rw [h1, alt_succ, d_even, d_odd]
    have := ih (s + 1); have := d_le s; omega

lemma alt_odd_even (m s : ℕ) : alt (2 * m + 1) (2 * s) + alt m s = 2 * m + 1 := by
  rw [alt_succ', show 2 * s + 2 * m = 2 * (s + m) by ring, d_even]
  have := alt_even_even m s; omega

lemma alt_odd_odd (m s : ℕ) : alt (2 * m + 1) (2 * s + 1) + alt (m + 1) s = 2 * m + 1 := by
  rw [alt_succ, show 2 * s + 1 + 1 = 2 * (s + 1) by ring, d_odd, alt_succ]
  have := alt_even_even m (s + 1); have := d_le s; omega


/-- (lo L, hi L): explicit recursion for the least and greatest number of letter changes. -/
def lh : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | 1 => (0, 1)
  | (n + 2) =>
    if h : (n + 2) % 2 = 0 then
      ((n + 2) - (lh ((n + 2) / 2)).2, (n + 2) - (lh ((n + 2) / 2)).1)
    else
      ((n + 2) - (lh ((n + 2) / 2 + 1)).2, (n + 2) - (lh ((n + 2) / 2)).1)
decreasing_by all_goals omega

lemma lh_even (m : ℕ) (hm : 1 ≤ m) :
    lh (2 * m) = (2 * m - (lh m).2, 2 * m - (lh m).1) := by
  obtain ⟨n, hn⟩ : ∃ n, 2 * m = n + 2 := ⟨2 * m - 2, by omega⟩
  rw [hn, lh, dif_pos (by omega), show (n + 2) / 2 = m by omega]

lemma lh_odd (m : ℕ) (hm : 1 ≤ m) :
    lh (2 * m + 1) = (2 * m + 1 - (lh (m + 1)).2, 2 * m + 1 - (lh m).1) := by
  obtain ⟨n, hn⟩ : ∃ n, 2 * m + 1 = n + 2 := ⟨2 * m - 1, by omega⟩
  rw [hn, lh, dif_neg (by omega), show (n + 2) / 2 = m by omega]

/-- The set of letter-change counts of factors with L edges. -/
def A (L : ℕ) : Set ℕ := {a | ∃ s, alt L s = a}

lemma unpack {L lo hi : ℕ} (h : A L = Set.Icc lo hi) :
    (∀ s, lo ≤ alt L s ∧ alt L s ≤ hi) ∧ (∀ a, lo ≤ a → a ≤ hi → ∃ s, alt L s = a) := by
  constructor
  · intro s
    have : alt L s ∈ A L := ⟨s, rfl⟩
    rw [h] at this; exact this
  · intro a h1 h2
    have : a ∈ Set.Icc lo hi := ⟨h1, h2⟩
    rw [← h] at this; exact this

lemma facts {L lo hi : ℕ} (h : A L = Set.Icc lo hi) : lo ≤ hi ∧ hi ≤ L := by
  obtain ⟨h1, h2⟩ := unpack h
  have := h1 0
  refine ⟨le_trans this.1 this.2, ?_⟩
  obtain ⟨s, hs⟩ := h2 hi (le_trans this.1 this.2) le_rfl
  rw [← hs]; exact alt_le L s

lemma d_zero : d 0 = 1 := by
  unfold d; rw [tm_zero, show (0 : ℕ) + 1 = 2 * 0 + 1 by rfl, tm_two_mul_add_one, tm_zero]; simp

lemma d_one : d 1 = 0 := by
  unfold d
  rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, tm_two_mul_add_one, show 2 * 0 + 1 + 1 = 2 * 1 by rfl,
    tm_two_mul, show (1 : ℕ) = 2 * 0 + 1 by rfl, tm_two_mul_add_one]
  simp

/-- **Alternation counts fill an explicit interval.** -/
theorem alternations_eq_Icc (L : ℕ) : A L = Set.Icc (lh L).1 (lh L).2 := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    rcases Nat.lt_or_ge L 2 with hL | hL
    · interval_cases L
      · ext a; simp [A, alt_zero, lh, eq_comm]
      · ext a
        simp only [A, Set.mem_ofPred_eq, Set.mem_Icc, lh]
        constructor
        · rintro ⟨s, rfl⟩
          have := d_le s
          simp [alt, this]
        · rintro ⟨-, ha⟩
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
          · exact ⟨1, by simp [alt, d_one]⟩
          · exact ⟨0, by simp [alt, d_zero]⟩
    rcases Nat.even_or_odd' L with ⟨m, rfl | rfl⟩
    · -- even length 2m, m ≥ 1
      have hm : 1 ≤ m := by omega
      have IH := ih m (by omega)
      obtain ⟨u1, u2⟩ := unpack IH
      obtain ⟨f1, f2⟩ := facts IH
      rw [lh_even m hm]
      ext a
      simp only [A, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨s, rfl⟩
        rcases Nat.even_or_odd' s with ⟨s', rfl | rfl⟩
        · have := alt_even_even m s'; have := u1 s'; omega
        · have := alt_even_odd m s'; have := u1 s'; omega
      · rintro ⟨h1, h2⟩
        obtain ⟨s', hs'⟩ := u2 (2 * m - a) (by omega) (by omega)
        refine ⟨2 * s', ?_⟩
        have := alt_even_even m s'; omega
    · -- odd length 2m+1, m ≥ 1
      have hm : 1 ≤ m := by omega
      have IH := ih m (by omega)
      have IH1 := ih (m + 1) (by omega)
      obtain ⟨u1, u2⟩ := unpack IH
      obtain ⟨v1, v2⟩ := unpack IH1
      obtain ⟨f1, f2⟩ := facts IH
      obtain ⟨g1, g2⟩ := facts IH1
      -- monotonicity facts
      obtain ⟨s0, hs0⟩ := v2 (lh (m + 1)).1 le_rfl g1
      obtain ⟨s1, hs1⟩ := u2 (lh m).2 f1 le_rfl
      have k1 : (lh m).1 ≤ (lh (m + 1)).1 := by
        have := alt_succ' m s0; have := u1 s0; omega
      have k2 : (lh m).2 ≤ (lh (m + 1)).2 := by
        have := alt_succ' m s1; have := v1 s1; omega
      have k3 : (lh (m + 1)).1 ≤ (lh m).2 + 1 := by
        have := alt_succ' m s1; have := v1 s1; have := d_le (s1 + m); omega
      rw [lh_odd m hm]
      ext a
      simp only [A, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨s, rfl⟩
        rcases Nat.even_or_odd' s with ⟨s', rfl | rfl⟩
        · have := alt_odd_even m s'; have := u1 s'; omega
        · have := alt_odd_odd m s'; have := v1 s'; omega
      · rintro ⟨h1, h2⟩
        by_cases hc : 2 * m + 1 - a ≤ (lh m).2
        · obtain ⟨s', hs'⟩ := u2 (2 * m + 1 - a) (by omega) hc
          exact ⟨2 * s', by have := alt_odd_even m s'; omega⟩
        · obtain ⟨s', hs'⟩ := v2 (2 * m + 1 - a) (by omega) (by omega)
          exact ⟨2 * s' + 1, by have := alt_odd_odd m s'; omega⟩

/-! ### Reduced abelian complexity -/

/-- The factor of length L starting at position s. -/
def factor (L s : ℕ) : List Bool := (List.range L).map (fun i => tm (s + i))

/-- Run reduction: collapse each maximal run of equal letters to one letter. -/
def red (w : List Bool) : List Bool := w.destutter (· ≠ ·)

/-- Reduced abelian complexity (Campbell–Currie–Rampersad): the number of classes of length-L factors,
where v ~ w iff red v is a rearrangement of red w, i.e. they have the same multiset. -/
noncomputable def rho (L : ℕ) : ℕ :=
  Set.ncard (Set.range (fun s => ((red (factor L s) : List Bool) : Multiset Bool)))

lemma factor_succ (L s : ℕ) : factor (L + 1) s = tm s :: factor L (s + 1) := by
  unfold factor
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  refine List.cons_eq_cons.mpr ⟨by simp, ?_⟩
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  congr 1; omega

/-- Alternating word of length r starting with b. -/
def alw : Bool → ℕ → List Bool
  | _, 0 => []
  | b, r + 1 => b :: alw (!b) r

lemma destutter'_factor (L s : ℕ) :
    (factor L (s + 1)).destutter' (· ≠ ·) (tm s) = alw (tm s) (alt L s + 1) := by
  induction L generalizing s with
  | zero => simp [factor, alt_zero, alw]
  | succ L ih =>
    rw [factor_succ, List.destutter'_cons, alt_succ]
    by_cases h : tm s = tm (s + 1)
    · have hd : d s = 0 := by unfold d; simp [h]
      rw [if_neg (by simpa using h), hd, zero_add, h, ih (s + 1)]
    · have hd : d s = 1 := by unfold d; simp [h]
      rw [if_pos h, ih (s + 1), hd]
      have hb : tm (s + 1) = !tm s := by cases h1 : tm s <;> cases h2 : tm (s + 1) <;> simp_all
      rw [hb, show 1 + alt L (s + 1) + 1 = (alt L (s + 1) + 1) + 1 by ring]
      rfl

lemma red_factor (L s : ℕ) : red (factor (L + 1) s) = alw (tm s) (alt L s + 1) := by
  rw [red, factor_succ, List.destutter_cons', destutter'_factor]

/-- (number of `true`, number of `false`) in `alw b r`. -/
def key (b : Bool) (r : ℕ) : ℕ × ℕ := if b then ((r + 1) / 2, r / 2) else (r / 2, (r + 1) / 2)

lemma count_alw (b : Bool) (r : ℕ) :
    (alw b r).count true = (key b r).1 ∧ (alw b r).count false = (key b r).2 := by
  induction r generalizing b with
  | zero => cases b <;> simp [alw, key]
  | succ r ih =>
    obtain ⟨h1, h2⟩ := ih (!b)
    cases b <;> simp [alw, key, List.count_cons] at h1 h2 ⊢ <;> omega

/-- Multisets over Bool are determined by the two counts. -/
def φ (p : ℕ × ℕ) : Multiset Bool := Multiset.replicate p.1 true + Multiset.replicate p.2 false

lemma φ_injective : Function.Injective φ := by
  intro p q h
  have h1 := congrArg (Multiset.count true) h
  have h2 := congrArg (Multiset.count false) h
  simp [φ, Multiset.count_replicate] at h1 h2
  exact Prod.ext h1 h2

lemma coe_alw (b : Bool) (r : ℕ) : ((alw b r : List Bool) : Multiset Bool) = φ (key b r) := by
  obtain ⟨h1, h2⟩ := count_alw b r
  ext a
  cases a <;> simp [φ, Multiset.count_replicate, h1, h2]

lemma key_sum (b : Bool) (r : ℕ) : (key b r).1 + (key b r).2 = r := by
  cases b <;> simp [key] <;> omega

lemma key_eq_iff (r : ℕ) : key true r = key false r ↔ r % 2 = 0 := by
  simp [key, Prod.ext_iff]; omega

/-- Complementation: adding a high power of two flips every letter. -/
lemma tm_pow_add (K x : ℕ) (hx : x < 2 ^ K) : tm (2 ^ K + x) = !tm x := by
  induction K generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    subst this
    rw [show 2 ^ 0 + 0 = 2 * 0 + 1 by rfl, tm_two_mul_add_one]
  | succ K ih =>
    rcases Nat.even_or_odd' x with ⟨q, rfl | rfl⟩
    · have hq : q < 2 ^ K := by rw [pow_succ] at hx; omega
      rw [show 2 ^ (K + 1) + 2 * q = 2 * (2 ^ K + q) by ring, tm_two_mul, tm_two_mul, ih q hq]
    · have hq : q < 2 ^ K := by rw [pow_succ] at hx; omega
      rw [show 2 ^ (K + 1) + (2 * q + 1) = 2 * (2 ^ K + q) + 1 by ring, tm_two_mul_add_one,
        tm_two_mul_add_one, ih q hq]

lemma alt_shift (L s K : ℕ) (h : s + L < 2 ^ K) : alt L (2 ^ K + s) = alt L s := by
  unfold alt
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  unfold d
  rw [show 2 ^ K + s + i = 2 ^ K + (s + i) by ring, show 2 ^ K + (s + i) + 1 = 2 ^ K + (s + i + 1) by ring,
    tm_pow_add K (s + i) (by omega), tm_pow_add K (s + i + 1) (by omega)]
  cases tm (s + i) <;> cases tm (s + i + 1) <;> simp

/-- The finite set of class keys at length L+1. -/
def S (L : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc (lh L).1 (lh L).2).biUnion (fun a => {key true (a + 1), key false (a + 1)})

lemma range_key (L : ℕ) :
    Set.range (fun s => key (tm s) (alt L s + 1)) = (S L : Set (ℕ × ℕ)) := by
  obtain ⟨u1, u2⟩ := unpack (alternations_eq_Icc L)
  ext p
  simp only [Set.mem_range, S, Finset.coe_biUnion, Finset.coe_Icc, Set.mem_iUnion, Finset.coe_insert,
    Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc, exists_prop]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨alt L s, u1 s, ?_⟩
    cases tm s <;> simp
  · rintro ⟨a, ha, hp⟩
    obtain ⟨s, hs⟩ := u2 a ha.1 ha.2
    have hK : s + L < 2 ^ (s + L + 1) := by
      have := Nat.lt_two_pow_self (n := s + L + 1); omega
    have hflip : tm (2 ^ (s + L + 1) + s) = !tm s := tm_pow_add _ s (by omega)
    have halt : alt L (2 ^ (s + L + 1) + s) = alt L s := alt_shift L s _ hK
    rcases hp with rfl | rfl
    · by_cases hb : tm s = true
      · exact ⟨s, by rw [hb, hs]⟩
      · exact ⟨2 ^ (s + L + 1) + s, by rw [hflip, halt, hs]; simp_all⟩
    · by_cases hb : tm s = false
      · exact ⟨s, by rw [hb, hs]⟩
      · exact ⟨2 ^ (s + L + 1) + s, by rw [hflip, halt, hs]; simp_all⟩

/-- Weight of run count r: 1 class if r is even, 2 classes if r is odd. -/
def w (r : ℕ) : ℕ := if r % 2 = 0 then 1 else 2

lemma card_S (L : ℕ) : (S L).card = ∑ a ∈ Finset.Icc (lh L).1 (lh L).2, w (a + 1) := by
  unfold S
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro a _
    unfold w
    by_cases h : (a + 1) % 2 = 0
    · rw [if_pos h, (key_eq_iff (a + 1)).mpr h]; simp
    · rw [if_neg h, Finset.card_insert_of_notMem (by simpa [key_eq_iff] using h)]; simp
  · intro a _ b _ hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    have e1 : p.1 + p.2 = a + 1 := by rcases hp with rfl | rfl <;> exact key_sum _ _
    have e2 : p.1 + p.2 = b + 1 := by rcases hq with rfl | rfl <;> exact key_sum _ _
    exact hab (by omega)

/-- **ρ as a weighted interval sum.** -/
theorem rho_succ (L : ℕ) : rho (L + 1) = ∑ a ∈ Finset.Icc (lh L).1 (lh L).2, w (a + 1) := by
  unfold rho
  have : (fun s => ((red (factor (L + 1) s) : List Bool) : Multiset Bool)) =
      φ ∘ (fun s => key (tm s) (alt L s + 1)) := by
    funext s; simp [red_factor, coe_alw]
  rw [this, Set.range_comp, Set.ncard_image_of_injective _ φ_injective, range_key,
    Set.ncard_coe_finset, card_S]

/-! ### The sign -/

lemma lh_4n1 (n : ℕ) (hn : 1 ≤ n) : lh (4 * n + 1) = (2 * n + (lh n).1, 2 * n + 1 + (lh n).2) := by
  obtain ⟨f1, f2⟩ := facts (alternations_eq_Icc n)
  rw [show 4 * n + 1 = 2 * (2 * n) + 1 by ring, lh_odd (2 * n) (by omega),
    show 2 * n + 1 = 2 * n + 1 by rfl, lh_odd n hn, lh_even n hn]
  simp only [Prod.mk.injEq]; constructor <;> omega

lemma lh_4n1' (n : ℕ) (hn : 1 ≤ n) : lh (4 * n - 1) = (2 * n - 1 + (lh n).1, 2 * n + (lh n).2) := by
  obtain ⟨f1, f2⟩ := facts (alternations_eq_Icc n)
  rw [show 4 * n - 1 = 2 * (2 * n - 1) + 1 by omega, lh_odd (2 * n - 1) (by omega),
    show 2 * n - 1 + 1 = 2 * n by omega, lh_even n hn]
  rcases Nat.lt_or_ge n 2 with h | h
  · have : n = 1 := by omega
    subst this
    simp [lh]
  · rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, lh_odd (n - 1) (by omega),
      show n - 1 + 1 = n by omega]
    simp only [Prod.mk.injEq]; constructor <;> omega

lemma shift_sum (f : ℕ → ℕ) (x y : ℕ) (h : x ≤ y + 1) :
    (∑ a ∈ Finset.Icc (x + 1) (y + 1), f a) + f x = (∑ a ∈ Finset.Icc x y, f a) + f (y + 1) := by
  rw [Finset.Icc_add_one_left_eq_Ioc, Finset.sum_Ioc_add_eq_sum_Icc h, Finset.sum_Icc_succ_top h]

/-- **The sign of ρ(4n+2) − ρ(4n)** (open problem of Campbell–Currie–Rampersad, arXiv:2509.16034):
for n ≥ 1 it equals (hi n mod 2) − (lo n mod 2), with (lo n, hi n) = `lh n`. -/
theorem rho_sign (n : ℕ) (hn : 1 ≤ n) :
    (rho (4 * n + 2) : ℤ) - rho (4 * n) = ((lh n).2 % 2 : ℕ) - ((lh n).1 % 2 : ℕ) := by
  obtain ⟨f1, f2⟩ := facts (alternations_eq_Icc n)
  have e1 : rho (4 * n + 2) = ∑ a ∈ Finset.Icc (2 * n + (lh n).1) (2 * n + 1 + (lh n).2), w (a + 1) := by
    rw [show 4 * n + 2 = (4 * n + 1) + 1 by ring, rho_succ, lh_4n1 n hn]
  have e2 : rho (4 * n) = ∑ a ∈ Finset.Icc (2 * n - 1 + (lh n).1) (2 * n + (lh n).2), w (a + 1) := by
    rw [show 4 * n = (4 * n - 1) + 1 by omega, rho_succ, lh_4n1' n hn]
  have hs := shift_sum (fun a => w (a + 1)) (2 * n - 1 + (lh n).1) (2 * n + (lh n).2) (by omega)
  rw [show 2 * n - 1 + (lh n).1 + 1 = 2 * n + (lh n).1 by omega,
    show 2 * n + (lh n).2 + 1 = 2 * n + 1 + (lh n).2 by ring] at hs
  have hw1 : w (2 * n + (lh n).1) = 1 + (lh n).1 % 2 := by unfold w; split_ifs <;> omega
  have hw2 : w (2 * n + 1 + (lh n).2 + 1) = 1 + (lh n).2 % 2 := by unfold w; split_ifs <;> omega
  rw [hw1, hw2] at hs
  rw [e1, e2]
  omega

/-! ### Closed form, ρ(4n), unboundedness -/

lemma sum_w (x y : ℕ) (h : x ≤ y + 1) :
    ∑ a ∈ Finset.Icc x y, w (a + 1) = (y + 1 - x) + (y + 2) / 2 - (x + 1) / 2 := by
  induction y with
  | zero =>
    rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
    · simp [w]
    · simp
  | succ y ih =>
    rcases Nat.lt_or_ge (y + 1) x with hx | hx
    · have : x = y + 2 := by omega
      subst this; simp; omega
    · rw [Finset.sum_Icc_succ_top hx, ih (by omega)]
      unfold w; split_ifs <;> omega

/-- **Closed form**: ρ(L+1) = (H − L + 1) + ⌊(H+2)/2⌋ − ⌊(L+1)/2⌋ with (L, H) = `lh L`. -/
theorem rho_closed (L : ℕ) :
    rho (L + 1) = ((lh L).2 + 1 - (lh L).1) + ((lh L).2 + 2) / 2 - ((lh L).1 + 1) / 2 := by
  obtain ⟨f1, f2⟩ := facts (alternations_eq_Icc L)
  rw [rho_succ, sum_w _ _ (by omega)]

/-- **ρ(4n) in terms of lo n, hi n** (cf. the paper's request for a recursion for ρ(4n)). -/
theorem rho_four_mul (n : ℕ) (hn : 1 ≤ n) :
    rho (4 * n) = ((lh n).2 + 2 - (lh n).1) + ((lh n).2 + 2) / 2 - (lh n).1 / 2 := by
  obtain ⟨f1, f2⟩ := facts (alternations_eq_Icc n)
  rw [show 4 * n = (4 * n - 1) + 1 by omega, rho_closed, lh_4n1' n hn]
  omega

/-- **A recursion for ρ(4n) and ρ(4n+2)** in terms of ρ(n+1) and the endpoint parities. -/
theorem rho_four_mul_rec (n : ℕ) (hn : 1 ≤ n) :
    rho (4 * n) = rho (n + 1) + 1 + (lh n).1 % 2 ∧
    rho (4 * n + 2) = rho (n + 1) + 1 + (lh n).2 % 2 := by
  obtain ⟨f1, f2⟩ := facts (alternations_eq_Icc n)
  have h4 := rho_four_mul n hn
  have h1 := rho_closed n
  have h42 : rho (4 * n + 2) = ((lh (4 * n + 1)).2 + 1 - (lh (4 * n + 1)).1) +
      ((lh (4 * n + 1)).2 + 2) / 2 - ((lh (4 * n + 1)).1 + 1) / 2 := rho_closed (4 * n + 1)
  rw [lh_4n1 n hn] at h42
  constructor <;> omega

/-- b 0 = 1, b (j+1) = 4 b j + 1. -/
def b : ℕ → ℕ
  | 0 => 1
  | j + 1 => 4 * b j + 1

lemma b_pos (j : ℕ) : 1 ≤ b j := by cases j <;> simp [b]

lemma width_b (j : ℕ) : (lh (b j)).2 = (lh (b j)).1 + j + 1 := by
  induction j with
  | zero => simp [b, lh]
  | succ j ih => rw [b, lh_4n1 _ (b_pos j)]; simp only; omega

/-- **ρ is unbounded** (hence not k-automatic for any k; this consequence was first written up,
without a kernel check, by the-omega-institute/trureturing). -/
theorem rho_unbounded (M : ℕ) : ∃ L, M < rho L := by
  refine ⟨b M + 1, ?_⟩
  rw [rho_closed]
  have := width_b M
  omega

end ThueMorseSign

#print axioms ThueMorseSign.rho_sign
#print axioms ThueMorseSign.rho_closed
#print axioms ThueMorseSign.rho_four_mul
#print axioms ThueMorseSign.rho_four_mul_rec
#print axioms ThueMorseSign.rho_unbounded
