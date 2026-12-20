import Init.Data.Rat.Lemmas

/-
The 3n−1 step: halve an even number, send an odd number to 3n−1.

Two cycles avoid 1:
`5 → 14 → 7 → 20 → 10 → 5` and the 18-cycle through 17.
Every `5 · 2^k` falls onto the first, and every `17 · 2^k` falls onto the second,
so none of these numbers reaches 1.

The two families are disjoint. Inside each family, and between the families,
the gaps exceed every bound. Distances between numbers that miss 1 are unbounded.

For an odd input, `3n−1` and `3n+1` never agree on having at least two factors of 2.
`3n+1` has at least two exactly when `n ≡ 1 (mod 4)`.
`3n−1` has at least two exactly when `n ≡ 3 (mod 4)`.
After `T` odd inputs the shares are `⌈T/2⌉/T` and `⌊T/2⌋/T`.
Both equal `1/2` when `T` is even. When `T` is odd they are `1/2 + 1/(2T)` and
`1/2 − 1/(2T)`. The difference is `0` or `1/T`.

Under `3n−1`, an odd `n ≡ 1 (mod 4)` greater than 1 climbs, and `n ≡ 3 (mod 4)` drops.
5 and 17 are in the climbing class. Under `3n+1` that same class drops.
The gaps below are one extra factor of 2: `5 · 2^N` along the ray through 5, and
`12 · 2^N` between the rays. Those gaps exceed every bound while the shares
differ by at most `1/T`.
-/

namespace CollatzMinus

/-- One unaccelerated `3n−1` step. An odd input goes to `3n−1`. -/
def step (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n - 1

/-- `k` applications of `step`, the first application on the outside. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iter k (step n)

/-- Some iterate of `step` carries `a` to `b`. -/
def reaches (a b : Nat) : Prop :=
  ∃ k : Nat, iter k a = b

/-- No iterate is 1. -/
def misses (n : Nat) : Prop :=
  ∀ k, iter k n ≠ 1

theorem iter_add (k m a : Nat) : iter (k + m) a = iter m (iter k a) := by
  induction k generalizing a with
  | zero => simp [iter]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [iter]
    exact ih (step a)

theorem step_mul_two (t : Nat) : step (t * 2) = t := by
  have hmod : t * 2 % 2 = 0 := Nat.mul_mod_left t 2
  simp [step, hmod]

/-- After `k` steps, `m * 2^k` has been divided down to `m`. -/
theorem halve_pow (m k : Nat) : iter k (m * 2 ^ k) = m := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    rw [Nat.pow_succ]
    have : m * (2 ^ k * 2) = m * 2 ^ k * 2 := by rw [← Nat.mul_assoc]
    rw [this]
    simp only [iter, step_mul_two]
    exact ih

theorem reaches_trans {a b c : Nat} (hab : reaches a b) (hbc : reaches b c) : reaches a c := by
  obtain ⟨k, hk⟩ := hab
  obtain ⟨m, hm⟩ := hbc
  refine ⟨k + m, ?_⟩
  rw [iter_add, hk, hm]

/-- `iter j (m * 2^k) = m * 2^(k-j)` while `j ≤ k`. -/
theorem iter_halve (m j k : Nat) (hj : j ≤ k) :
    iter j (m * 2 ^ k) = m * 2 ^ (k - j) := by
  induction j generalizing k with
  | zero => simp [iter]
  | succ j ih =>
    have hk : 1 ≤ k := by omega
    have hs : step (m * 2 ^ k) = m * 2 ^ (k - 1) := by
      have hpow : 2 ^ k = 2 ^ (k - 1) * 2 := by
        have hk' : k = (k - 1) + 1 := by omega
        conv =>
          lhs
          rw [hk']
        exact Nat.pow_succ 2 (k - 1)
      rw [hpow, ← Nat.mul_assoc, step_mul_two]
    rw [iter, hs]
    have hsub : (k - 1) - j = k - (j + 1) := by omega
    rw [ih (k - 1) (by omega), hsub]

/-- The first `steps` iterates avoid 1. -/
def avoidsUpTo (steps m : Nat) : Bool :=
  match steps with
  | 0 => true
  | s + 1 => decide (iter s m ≠ 1) && avoidsUpTo s m

theorem avoidsUpTo_spec (steps m r : Nat) (h : avoidsUpTo steps m = true) (hr : r < steps) :
    iter r m ≠ 1 := by
  induction steps generalizing r with
  | zero => omega
  | succ steps ih =>
    rw [avoidsUpTo] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hhead, htail⟩ := h
    by_cases hr' : r = steps
    · simpa [hr'] using hhead
    · exact ih r htail (by omega)

theorem iter_period_mul (p m q : Nat) (hloop : iter p m = m) : iter (q * p) m = m := by
  induction q with
  | zero => simp [iter]
  | succ q ih =>
    rw [Nat.succ_mul, iter_add, ih, hloop]

theorem iter_mod_period (p m k : Nat) (hloop : iter p m = m) :
    iter k m = iter (k % p) m := by
  have hdiv : k = p * (k / p) + k % p := (Nat.div_add_mod k p).symm
  conv =>
    lhs
    rw [hdiv, Nat.mul_comm p (k / p), iter_add, iter_period_mul p m (k / p) hloop]

theorem misses_of_cycle (p m : Nat) (hp : 0 < p) (hloop : iter p m = m)
    (havoid : avoidsUpTo p m = true) : misses m := by
  intro k
  rw [iter_mod_period p m k hloop]
  exact avoidsUpTo_spec p m (k % p) havoid (Nat.mod_lt k hp)

theorem five_cycle : iter 5 5 = 5 := by
  decide

theorem five_avoids : avoidsUpTo 5 5 = true := by
  decide

theorem five_misses : misses 5 :=
  misses_of_cycle 5 5 (by decide) five_cycle five_avoids

theorem seventeen_cycle : iter 18 17 = 17 := by
  decide

theorem seventeen_avoids : avoidsUpTo 18 17 = true := by
  decide

theorem seventeen_misses : misses 17 :=
  misses_of_cycle 18 17 (by decide) seventeen_cycle seventeen_avoids

/-- Halving down to a number that misses 1, the ray misses 1 as well. -/
theorem ray_misses {m : Nat} (hm : misses m) (h1 : 1 < m) (k j : Nat) :
    iter j (m * 2 ^ k) ≠ 1 := by
  by_cases hj : j ≤ k
  · rw [iter_halve m j k hj]
    intro h
    have hm1 : m = 1 := Nat.eq_one_of_mul_eq_one_right h
    omega
  · have : j = k + (j - k) := by omega
    rw [this, iter_add, halve_pow]
    exact hm (j - k)

theorem five_ray_misses (k : Nat) : misses (5 * 2 ^ k) :=
  fun j => ray_misses five_misses (by decide) k j

theorem seventeen_ray_misses (k : Nat) : misses (17 * 2 ^ k) :=
  fun j => ray_misses seventeen_misses (by decide) k j

theorem five_ray_reaches (k : Nat) : reaches (5 * 2 ^ k) 5 :=
  ⟨k, halve_pow 5 k⟩

theorem seventeen_ray_reaches (k : Nat) : reaches (17 * 2 ^ k) 17 :=
  ⟨k, halve_pow 17 k⟩

theorem five_ne_seventeen_pow (t : Nat) : 5 ≠ 17 * 2 ^ t := by
  intro h
  cases t with
  | zero => omega
  | succ t =>
    have he : 17 * 2 ^ (t + 1) % 2 = 0 := by
      have : 17 * 2 ^ (t + 1) = 17 * 2 ^ t * 2 := by
        rw [Nat.pow_succ, ← Nat.mul_assoc]
      rw [this]
      exact Nat.mul_mod_left (17 * 2 ^ t) 2
    have : (5 : Nat) % 2 = 0 := by rw [h, he]
    omega

theorem seventeen_ne_five_pow (t : Nat) : 17 ≠ 5 * 2 ^ t := by
  intro h
  cases t with
  | zero => omega
  | succ t =>
    have he : 5 * 2 ^ (t + 1) % 2 = 0 := by
      have : 5 * 2 ^ (t + 1) = 5 * 2 ^ t * 2 := by
        rw [Nat.pow_succ, ← Nat.mul_assoc]
      rw [this]
      exact Nat.mul_mod_left (5 * 2 ^ t) 2
    have : (17 : Nat) % 2 = 0 := by rw [h, he]
    omega

theorem rays_disjoint (a b : Nat) : 5 * 2 ^ a ≠ 17 * 2 ^ b := by
  intro h
  by_cases hab : a ≤ b
  · have hb : b = a + (b - a) := by omega
    rw [hb, Nat.pow_add] at h
    have hre : 17 * (2 ^ a * 2 ^ (b - a)) = 17 * 2 ^ (b - a) * 2 ^ a := by
      calc
        17 * (2 ^ a * 2 ^ (b - a)) = 2 ^ a * (17 * 2 ^ (b - a)) := Nat.mul_left_comm _ _ _
        _ = 17 * 2 ^ (b - a) * 2 ^ a := Nat.mul_comm _ _
    rw [hre] at h
    have h5 : 5 = 17 * 2 ^ (b - a) := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos a) h
    exact five_ne_seventeen_pow (b - a) h5
  · have hba : b ≤ a := by omega
    have ha : a = b + (a - b) := by omega
    rw [ha, Nat.pow_add] at h
    have hre : 5 * (2 ^ b * 2 ^ (a - b)) = 5 * 2 ^ (a - b) * 2 ^ b := by
      calc
        5 * (2 ^ b * 2 ^ (a - b)) = 2 ^ b * (5 * 2 ^ (a - b)) := Nat.mul_left_comm _ _ _
        _ = 5 * 2 ^ (a - b) * 2 ^ b := Nat.mul_comm _ _
    rw [hre] at h
    have h17 : 5 * 2 ^ (a - b) = 17 := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos b) h
    exact seventeen_ne_five_pow (a - b) h17.symm

theorem nat_lt_five_pow (N : Nat) : N < 5 * 2 ^ N := by
  induction N with
  | zero => decide
  | succ N ih =>
    have hle : N + 1 ≤ 5 * 2 ^ N := by omega
    have hpos : 0 < 5 * 2 ^ N :=
      (Nat.mul_pos_iff_of_pos_left (by decide : 0 < 5)).mpr (Nat.two_pow_pos N)
    have htwice : 5 * 2 ^ N + 5 * 2 ^ N = 5 * 2 ^ (N + 1) := by
      rw [← Nat.mul_two, Nat.pow_succ, Nat.mul_assoc]
    have : N + 1 < 5 * 2 ^ N + 5 * 2 ^ N := by omega
    simpa [htwice] using this

/-
Factors of 2 in `3n−1` and `3n+1`.

For odd `n`, exactly one of the two values has at least two factors of 2.
Counted over `1, 3, …, 2T−1`, the shares meet at one half, while the gaps
in the separation theorems keep growing by an extra factor of 2.
-/

/-- How many factors of 2 divide `n`. The value at 0 is recorded as 0. -/
def factorsOfTwo (n : Nat) : Nat :=
  if n = 0 then 0
  else if n % 2 = 0 then factorsOfTwo (n / 2) + 1
  else 0
termination_by n
decreasing_by
  exact Nat.div_lt_self (by omega) (by decide)

theorem factors_two_mul (m : Nat) (hm : 0 < m) :
    factorsOfTwo (m * 2) = factorsOfTwo m + 1 := by
  have hne : m * 2 ≠ 0 := Nat.ne_of_gt ((Nat.mul_pos_iff_of_pos_left hm).mpr (by decide))
  have hmod : m * 2 % 2 = 0 := Nat.mul_mod_left m 2
  have hdiv : m * 2 / 2 = m := Nat.mul_div_cancel m (by decide)
  rw [factorsOfTwo]
  simp [hne, hmod, hdiv]

theorem factors_odd (m : Nat) (hodd : m % 2 = 1) : factorsOfTwo m = 0 := by
  have hne : m ≠ 0 := by
    intro h
    simp [h] at hodd
  rw [factorsOfTwo]
  simp [hne, hodd]

/-- `n = 4k+1` gives `3n−1` exactly one factor of 2. -/
theorem minus_one_factor (k : Nat) :
    factorsOfTwo (3 * (4 * k + 1) - 1) = 1 := by
  have hval : 3 * (4 * k + 1) - 1 = (6 * k + 1) * 2 := by omega
  have hodd : (6 * k + 1) % 2 = 1 := by omega
  rw [hval, factors_two_mul (6 * k + 1) (by omega), factors_odd _ hodd]

/-- `n = 4k+3` gives `3n−1` at least two factors of 2. -/
theorem minus_at_least_two (k : Nat) :
    2 ≤ factorsOfTwo (3 * (4 * k + 3) - 1) := by
  have hval : 3 * (4 * k + 3) - 1 = (3 * k + 2) * 2 * 2 := by omega
  have hpos : 0 < 3 * k + 2 := by omega
  have hpos2 : 0 < (3 * k + 2) * 2 := (Nat.mul_pos_iff_of_pos_left hpos).mpr (by decide)
  rw [hval, factors_two_mul _ hpos2, factors_two_mul _ hpos]
  omega

/-- `n = 4k+1` gives `3n+1` at least two factors of 2. -/
theorem plus_at_least_two (k : Nat) :
    2 ≤ factorsOfTwo (3 * (4 * k + 1) + 1) := by
  have hval : 3 * (4 * k + 1) + 1 = (3 * k + 1) * 2 * 2 := by omega
  have hpos : 0 < 3 * k + 1 := by omega
  have hpos2 : 0 < (3 * k + 1) * 2 := (Nat.mul_pos_iff_of_pos_left hpos).mpr (by decide)
  rw [hval, factors_two_mul _ hpos2, factors_two_mul _ hpos]
  omega

/-- `n = 4k+3` gives `3n+1` exactly one factor of 2. -/
theorem plus_one_factor (k : Nat) :
    factorsOfTwo (3 * (4 * k + 3) + 1) = 1 := by
  have hval : 3 * (4 * k + 3) + 1 = (6 * k + 5) * 2 := by omega
  have hodd : (6 * k + 5) % 2 = 1 := by omega
  rw [hval, factors_two_mul (6 * k + 5) (by omega), factors_odd _ hodd]

/-- The `i`-th odd positive integer, starting at `i = 0`. -/
def oddInput (i : Nat) : Nat := 2 * i + 1

theorem plus_heavy_of_index (i : Nat) :
    2 ≤ factorsOfTwo (3 * oddInput i + 1) ↔ i % 2 = 0 := by
  cases Nat.mod_two_eq_zero_or_one i with
  | inl h =>
    have hid : i = 2 * (i / 2) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)).symm
    have hi : oddInput i = 4 * (i / 2) + 1 := by
      rw [oddInput, hid]
      omega
    rw [hi]
    constructor
    · intro _
      exact h
    · intro _
      exact plus_at_least_two (i / 2)
  | inr h =>
    have hid : i = 2 * (i / 2) + 1 := by simpa [h] using (Nat.div_add_mod i 2).symm
    have hi : oddInput i = 4 * (i / 2) + 3 := by
      rw [oddInput, hid]
      omega
    rw [hi]
    constructor
    · intro hle
      have := plus_one_factor (i / 2)
      omega
    · intro he
      omega

theorem minus_heavy_of_index (i : Nat) :
    2 ≤ factorsOfTwo (3 * oddInput i - 1) ↔ i % 2 = 1 := by
  cases Nat.mod_two_eq_zero_or_one i with
  | inl h =>
    have hid : i = 2 * (i / 2) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)).symm
    have hi : oddInput i = 4 * (i / 2) + 1 := by
      rw [oddInput, hid]
      omega
    rw [hi]
    constructor
    · intro hle
      have := minus_one_factor (i / 2)
      omega
    · intro ho
      omega
  | inr h =>
    have hid : i = 2 * (i / 2) + 1 := by simpa [h] using (Nat.div_add_mod i 2).symm
    have hi : oddInput i = 4 * (i / 2) + 3 := by
      rw [oddInput, hid]
      omega
    rw [hi]
    constructor
    · intro _
      exact h
    · intro _
      exact minus_at_least_two (i / 2)

/-- For every odd positive, the two maps disagree on "at least two factors of 2". -/
theorem factors_disagree (t : Nat) :
    (2 ≤ factorsOfTwo (3 * oddInput t + 1)) ≠ (2 ≤ factorsOfTwo (3 * oddInput t - 1)) := by
  intro hEq
  cases Nat.mod_two_eq_zero_or_one t with
  | inl h =>
    have hp : 2 ≤ factorsOfTwo (3 * oddInput t + 1) := (plus_heavy_of_index t).mpr h
    have hnot : ¬ 2 ≤ factorsOfTwo (3 * oddInput t - 1) := by
      intro hle
      have : t % 2 = 1 := (minus_heavy_of_index t).mp hle
      omega
    rw [hEq] at hp
    exact hnot hp
  | inr h =>
    have hm : 2 ≤ factorsOfTwo (3 * oddInput t - 1) := (minus_heavy_of_index t).mpr h
    have hnot : ¬ 2 ≤ factorsOfTwo (3 * oddInput t + 1) := by
      intro hle
      have : t % 2 = 0 := (plus_heavy_of_index t).mp hle
      omega
    rw [← hEq] at hm
    exact hnot hm

theorem step_odd (n : Nat) (h : n % 2 = 1) : step n = 3 * n - 1 := by
  unfold step
  split
  · next he => omega
  · rfl

theorem step_even (n : Nat) (h : n % 2 = 0) : step n = n / 2 := by
  unfold step
  simp [h]

/-- One unaccelerated `3n+1` step. -/
def plusStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- `k` applications of `plusStep`, the first application on the outside. -/
def plusIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => plusIter k (plusStep n)

theorem plusStep_odd (n : Nat) (h : n % 2 = 1) : plusStep n = 3 * n + 1 := by
  unfold plusStep
  split
  · next he => omega
  · rfl

theorem plusStep_even (n : Nat) (h : n % 2 = 0) : plusStep n = n / 2 := by
  unfold plusStep
  simp [h]

/-- `n = 4k+1` with `k > 0` climbs under `3n−1`: two steps reach `6k+1 > n`. -/
theorem minus_climbs (k : Nat) (hk : 0 < k) :
    iter 2 (4 * k + 1) = 6 * k + 1 ∧ 4 * k + 1 < 6 * k + 1 := by
  have hodd : (4 * k + 1) % 2 = 1 := by omega
  have hstep := step_odd (4 * k + 1) hodd
  have hval : 3 * (4 * k + 1) - 1 = (6 * k + 1) * 2 := by omega
  have hmod : (6 * k + 1) * 2 % 2 = 0 := Nat.mul_mod_left (6 * k + 1) 2
  have hdiv : (6 * k + 1) * 2 / 2 = 6 * k + 1 := Nat.mul_div_cancel (6 * k + 1) (by decide)
  constructor
  · rw [iter, hstep, hval, iter, step_even _ hmod, hdiv]
    rw [iter]
  · omega

/-- `n = 4k+3` drops under `3n−1`: three steps reach `3k+2 < n`. -/
theorem minus_drops (k : Nat) :
    iter 3 (4 * k + 3) = 3 * k + 2 ∧ 3 * k + 2 < 4 * k + 3 := by
  have hodd : (4 * k + 3) % 2 = 1 := by omega
  have hstep := step_odd (4 * k + 3) hodd
  have hval : 3 * (4 * k + 3) - 1 = ((3 * k + 2) * 2) * 2 := by omega
  have hmod1 : ((3 * k + 2) * 2) * 2 % 2 = 0 := Nat.mul_mod_left _ 2
  have hdiv1 : ((3 * k + 2) * 2) * 2 / 2 = (3 * k + 2) * 2 := Nat.mul_div_cancel _ (by decide)
  have hmod2 : (3 * k + 2) * 2 % 2 = 0 := Nat.mul_mod_left _ 2
  have hdiv2 : (3 * k + 2) * 2 / 2 = 3 * k + 2 := Nat.mul_div_cancel _ (by decide)
  constructor
  · rw [iter, hstep, hval, iter, step_even _ hmod1, hdiv1, iter, step_even _ hmod2, hdiv2]
    rw [iter]
  · omega

/-- `n = 4k+1` with `k > 0` drops under `3n+1`: three steps reach `3k+1 < n`. -/
theorem plus_drops (k : Nat) (hk : 0 < k) :
    plusIter 3 (4 * k + 1) = 3 * k + 1 ∧ 3 * k + 1 < 4 * k + 1 := by
  have hodd : (4 * k + 1) % 2 = 1 := by omega
  have hstep := plusStep_odd (4 * k + 1) hodd
  have hval : 3 * (4 * k + 1) + 1 = ((3 * k + 1) * 2) * 2 := by omega
  have hmod1 : ((3 * k + 1) * 2) * 2 % 2 = 0 := Nat.mul_mod_left _ 2
  have hdiv1 : ((3 * k + 1) * 2) * 2 / 2 = (3 * k + 1) * 2 := Nat.mul_div_cancel _ (by decide)
  have hmod2 : (3 * k + 1) * 2 % 2 = 0 := Nat.mul_mod_left _ 2
  have hdiv2 : (3 * k + 1) * 2 / 2 = 3 * k + 1 := Nat.mul_div_cancel _ (by decide)
  constructor
  · rw [plusIter, hstep, hval, plusIter, plusStep_even _ hmod1, hdiv1, plusIter,
      plusStep_even _ hmod2, hdiv2]
    rw [plusIter]
  · omega

/-- `n = 4k+3` climbs under `3n+1`: two steps reach `6k+5 > n`. -/
theorem plus_climbs (k : Nat) :
    plusIter 2 (4 * k + 3) = 6 * k + 5 ∧ 4 * k + 3 < 6 * k + 5 := by
  have hodd : (4 * k + 3) % 2 = 1 := by omega
  have hstep := plusStep_odd (4 * k + 3) hodd
  have hval : 3 * (4 * k + 3) + 1 = (6 * k + 5) * 2 := by omega
  have hmod : (6 * k + 5) * 2 % 2 = 0 := Nat.mul_mod_left (6 * k + 5) 2
  have hdiv : (6 * k + 5) * 2 / 2 = 6 * k + 5 := Nat.mul_div_cancel (6 * k + 5) (by decide)
  constructor
  · rw [plusIter, hstep, hval, plusIter, plusStep_even _ hmod, hdiv]
    rw [plusIter]
  · omega

theorem five_one_factor : factorsOfTwo (3 * 5 - 1) = 1 := by
  simpa using minus_one_factor 1

theorem seventeen_one_factor : factorsOfTwo (3 * 17 - 1) = 1 := by
  simpa using minus_one_factor 4

theorem five_climbs : iter 2 5 = 7 ∧ 5 < 7 := by
  simpa using minus_climbs 1 (by decide)

theorem seventeen_climbs : iter 2 17 = 25 ∧ 17 < 25 := by
  simpa using minus_climbs 4 (by decide)

theorem five_plus_factors : factorsOfTwo (3 * 5 + 1) = 4 := by
  have h : 3 * 5 + 1 = (((1 * 2) * 2) * 2) * 2 := by decide
  rw [h, factors_two_mul (((1 * 2) * 2) * 2) (by decide),
    factors_two_mul ((1 * 2) * 2) (by decide), factors_two_mul (1 * 2) (by decide),
    factors_two_mul 1 (by decide), factors_odd 1 (by decide)]

theorem seventeen_plus_factors : factorsOfTwo (3 * 17 + 1) = 2 := by
  have h : 3 * 17 + 1 = (13 * 2) * 2 := by decide
  have hodd : 13 % 2 = 1 := by decide
  rw [h, factors_two_mul (13 * 2) (by decide), factors_two_mul 13 (by decide),
    factors_odd 13 hodd]

theorem five_plus_drops : plusIter 3 5 = 4 ∧ 4 < 5 := by
  simpa using plus_drops 1 (by decide)

theorem seventeen_plus_drops : plusIter 3 17 = 13 ∧ 13 < 17 := by
  simpa using plus_drops 4 (by decide)

/-- How many of the first `T` odd positives have at least two factors of 2 in `3n+1`. -/
def countPlus : Nat → Nat
  | 0 => 0
  | T + 1 => countPlus T + if 2 ≤ factorsOfTwo (3 * oddInput T + 1) then 1 else 0

/-- How many of the first `T` odd positives have at least two factors of 2 in `3n−1`. -/
def countMinus : Nat → Nat
  | 0 => 0
  | T + 1 => countMinus T + if 2 ≤ factorsOfTwo (3 * oddInput T - 1) then 1 else 0

theorem countPlus_double (T : Nat) : 2 * countPlus T = T + T % 2 := by
  induction T with
  | zero => rfl
  | succ T ih =>
    cases Nat.mod_two_eq_zero_or_one T with
    | inl h =>
      have hsucc : (T + 1) % 2 = 1 := by
        have hd : 2 ∣ T := Nat.dvd_of_mod_eq_zero h
        have hT : T = 2 * (T / 2) := (Nat.mul_div_cancel' hd).symm
        have : T + 1 = 2 * (T / 2) + 1 := by omega
        rw [this, Nat.add_comm, Nat.add_mul_mod_self_left]
      have hif : (if 2 ≤ factorsOfTwo (3 * oddInput T + 1) then 1 else 0) = 1 := by
        have hheavy : 2 ≤ factorsOfTwo (3 * oddInput T + 1) := (plus_heavy_of_index T).mpr h
        simp [hheavy]
      rw [countPlus, hif, Nat.mul_add, ih, h, hsucc]
    | inr h =>
      have hsucc : (T + 1) % 2 = 0 := by
        have hT : T = 2 * (T / 2) + 1 := by simpa [h] using (Nat.div_add_mod T 2).symm
        have : T + 1 = 2 * (T / 2 + 1) := by omega
        rw [this]
        exact Nat.mul_mod_right 2 (T / 2 + 1)
      have hif : (if 2 ≤ factorsOfTwo (3 * oddInput T + 1) then 1 else 0) = 0 := by
        have hheavy : ¬ 2 ≤ factorsOfTwo (3 * oddInput T + 1) := by
          intro hle
          have : T % 2 = 0 := (plus_heavy_of_index T).mp hle
          omega
        simp [hheavy]
      rw [countPlus, hif, Nat.add_zero, ih, h, hsucc]

theorem countMinus_double (T : Nat) : 2 * countMinus T = T - T % 2 := by
  induction T with
  | zero => rfl
  | succ T ih =>
    cases Nat.mod_two_eq_zero_or_one T with
    | inl h =>
      have hsucc : (T + 1) % 2 = 1 := by
        have hd : 2 ∣ T := Nat.dvd_of_mod_eq_zero h
        have hT : T = 2 * (T / 2) := (Nat.mul_div_cancel' hd).symm
        have : T + 1 = 2 * (T / 2) + 1 := by omega
        rw [this, Nat.add_comm, Nat.add_mul_mod_self_left]
      have hif : (if 2 ≤ factorsOfTwo (3 * oddInput T - 1) then 1 else 0) = 0 := by
        have hheavy : ¬ 2 ≤ factorsOfTwo (3 * oddInput T - 1) := by
          intro hle
          have : T % 2 = 1 := (minus_heavy_of_index T).mp hle
          omega
        simp [hheavy]
      rw [countMinus, hif, Nat.add_zero, ih, h, hsucc]
      omega
    | inr h =>
      have hsucc : (T + 1) % 2 = 0 := by
        have hT : T = 2 * (T / 2) + 1 := by simpa [h] using (Nat.div_add_mod T 2).symm
        have : T + 1 = 2 * (T / 2 + 1) := by omega
        rw [this]
        exact Nat.mul_mod_right 2 (T / 2 + 1)
      have hif : (if 2 ≤ factorsOfTwo (3 * oddInput T - 1) then 1 else 0) = 1 := by
        have hheavy : 2 ≤ factorsOfTwo (3 * oddInput T - 1) := (minus_heavy_of_index T).mpr h
        simp [hheavy]
      rw [countMinus, hif, Nat.mul_add, ih, h, hsucc]
      omega

theorem even_succ_div_two (T : Nat) (h : T % 2 = 0) : (T + 1) / 2 = T / 2 := by
  have hd : 2 ∣ T := Nat.dvd_of_mod_eq_zero h
  have hT : 2 * (T / 2) = T := Nat.mul_div_cancel' hd
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm, hT]
    omega
  · have hhi : (T / 2 + 1) * 2 = T + 2 := by
      rw [Nat.add_mul, Nat.mul_comm (T / 2) 2, hT]
    rw [hhi]
    omega

/-- The `3n+1` share's numerator is `⌈T/2⌉`. -/
theorem countPlus_eq (T : Nat) : countPlus T = (T + 1) / 2 := by
  have h := countPlus_double T
  cases Nat.mod_two_eq_zero_or_one T with
  | inl he =>
    rw [he, Nat.add_zero] at h
    have hdiv : (T + 1) / 2 = T / 2 := even_succ_div_two T he
    rw [hdiv]
    conv =>
      rhs
      rw [← h]
    exact (Nat.mul_div_cancel_left (countPlus T) (by decide)).symm
  | inr ho =>
    rw [ho] at h
    conv =>
      rhs
      rw [← h]
    exact (Nat.mul_div_cancel_left (countPlus T) (by decide)).symm

/-- The `3n−1` share's numerator is `⌊T/2⌋`. -/
theorem countMinus_eq (T : Nat) : countMinus T = T / 2 := by
  have h := countMinus_double T
  have hsplit : T - T % 2 = 2 * (T / 2) := by
    have := (Nat.div_add_mod T 2).symm
    omega
  rw [← Nat.mul_div_cancel_left (countMinus T) (n := 2) (by decide), h, hsplit]
  exact Nat.mul_div_cancel_left (T / 2) (n := 2) (by decide)

/-- The two numerators differ by `T % 2`, so by 0 or by 1. -/
theorem counts_differ (T : Nat) : countPlus T = countMinus T + T % 2 := by
  have hp := countPlus_double T
  have hm := countMinus_double T
  cases Nat.mod_two_eq_zero_or_one T with
  | inl h =>
    rw [h, Nat.add_zero] at hp
    rw [h, Nat.sub_zero] at hm
    have : countPlus T = countMinus T :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by rw [hp, hm])
    simp [h, this]
  | inr h =>
    rw [h] at hp
    rw [h] at hm
    have hsum : countMinus T + 1 = countPlus T := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [Nat.mul_add, hm, hp]
      omega
    rw [h]
    omega

theorem rat_share (count body T : Nat) (hT : 0 < T) (h : 2 * count = body) :
    ((count : Nat) : Rat) / (T : Rat) = ((body : Nat) : Rat) / ((2 * T : Nat) : Rat) := by
  have hz : 2 * T ≠ 0 := Nat.mul_ne_zero (by decide) (Nat.ne_of_gt hT)
  have hL : ((count : Nat) : Rat) / (T : Rat) = mkRat (count : Int) T :=
    (Rat.mkRat_eq_div (count : Int) T).symm
  have hR : ((body : Nat) : Rat) / ((2 * T : Nat) : Rat) = mkRat (body : Int) (2 * T) :=
    (Rat.mkRat_eq_div (body : Int) (2 * T)).symm
  rw [hL, hR]
  apply (Rat.mkRat_eq_iff (Nat.ne_of_gt hT) hz).mpr
  have hbody : (body : Int) = (2 : Int) * (count : Int) := by
    rw [← h]
    simp [Int.natCast_mul]
  calc
    (count : Int) * ((2 * T : Nat) : Int)
        = (count : Int) * ((2 : Int) * (T : Int)) := by simp [Int.natCast_mul]
      _ = (count : Int) * (2 : Int) * (T : Int) := by rw [← Int.mul_assoc]
      _ = (2 : Int) * (count : Int) * (T : Int) := by rw [Int.mul_comm (count : Int) 2]
      _ = (2 : Int) * ((count : Int) * (T : Int)) := by rw [Int.mul_assoc]
      _ = (body : Int) * (T : Int) := by rw [hbody, ← Int.mul_assoc]

theorem half_cancel (T : Nat) (hT : 0 < T) :
    ((T : Nat) : Rat) / ((2 * T : Nat) : Rat) = (1 : Rat) / 2 := by
  have hz : 2 * T ≠ 0 := Nat.mul_ne_zero (by decide) (Nat.ne_of_gt hT)
  have hL : ((T : Nat) : Rat) / ((2 * T : Nat) : Rat) = mkRat (T : Int) (2 * T) :=
    (Rat.mkRat_eq_div (T : Int) (2 * T)).symm
  have hR : (1 : Rat) / 2 = mkRat (1 : Int) 2 := (Rat.mkRat_eq_div (1 : Int) 2).symm
  rw [hL, hR]
  apply (Rat.mkRat_eq_iff hz (by decide)).mpr
  simp [Int.natCast_mul, Int.mul_comm]

theorem half_plus (T : Nat) (hT : 0 < T) :
    (1 : Rat) / 2 + (1 : Rat) / ((2 * T : Nat) : Rat) =
      ((T + 1 : Nat) : Rat) / ((2 * T : Nat) : Rat) := by
  have hz : 2 * T ≠ 0 := Nat.mul_ne_zero (by decide) (Nat.ne_of_gt hT)
  have h1 : (1 : Rat) / 2 = mkRat (1 : Int) 2 := (Rat.mkRat_eq_div (1 : Int) 2).symm
  have h2 : (1 : Rat) / ((2 * T : Nat) : Rat) = mkRat (1 : Int) (2 * T) :=
    (Rat.mkRat_eq_div (1 : Int) (2 * T)).symm
  have hR : ((T + 1 : Nat) : Rat) / ((2 * T : Nat) : Rat) =
      mkRat ((T + 1 : Nat) : Int) (2 * T) :=
    (Rat.mkRat_eq_div ((T + 1 : Nat) : Int) (2 * T)).symm
  rw [h1, h2, hR]
  rw [Rat.mkRat_add_mkRat (n₁ := (1 : Int)) (n₂ := (1 : Int)) (d₁ := 2) (d₂ := 2 * T)
    (z₁ := by decide) (z₂ := hz)]
  have hnum : (1 : Int) * ((2 * T : Nat) : Int) + (1 : Int) * ((2 : Nat) : Int) =
      (2 : Int) * ((T + 1 : Nat) : Int) := by
    simp [Int.natCast_mul, Int.natCast_add, Int.one_mul]
    omega
  rw [hnum]
  have hmul := Rat.mkRat_mul_left (n := ((T + 1 : Nat) : Int)) (d := 2 * T) (a := 2) (by decide)
  simpa [Int.natCast_mul, Nat.mul_assoc] using hmul

theorem half_minus (T : Nat) (hT : 0 < T) :
    (1 : Rat) / 2 - (1 : Rat) / ((2 * T : Nat) : Rat) =
      ((T - 1 : Nat) : Rat) / ((2 * T : Nat) : Rat) := by
  have hz2 : (2 : Int) ≠ 0 := by decide
  have hz : ((2 * T : Nat) : Int) ≠ 0 := by
    intro hzero
    exact Nat.mul_ne_zero (by decide) (Nat.ne_of_gt hT) (Int.ofNat_eq_zero.mp hzero)
  have h1 : (1 : Rat) / 2 = Rat.divInt (1 : Int) (2 : Int) :=
    (Rat.divInt_eq_div (1 : Int) (2 : Int)).symm
  have h2 : (1 : Rat) / ((2 * T : Nat) : Rat) =
      Rat.divInt (1 : Int) ((2 * T : Nat) : Int) :=
    (Rat.divInt_eq_div (1 : Int) ((2 * T : Nat) : Int)).symm
  have hR : ((T - 1 : Nat) : Rat) / ((2 * T : Nat) : Rat) =
      Rat.divInt ((T - 1 : Nat) : Int) ((2 * T : Nat) : Int) :=
    (Rat.divInt_eq_div ((T - 1 : Nat) : Int) ((2 * T : Nat) : Int)).symm
  rw [h1, h2, hR]
  rw [Rat.divInt_sub_divInt (1 : Int) (1 : Int) hz2 hz]
  have hnat : 2 * T = 2 * (T - 1) + 2 := by omega
  have hnum : (1 : Int) * ((2 * T : Nat) : Int) - (1 : Int) * (2 : Int) =
      (2 : Int) * ((T - 1 : Nat) : Int) := by
    rw [show ((2 * T : Nat) : Int) = (((2 * (T - 1) + 2 : Nat) : Int)) by rw [hnat]]
    simp [Int.natCast_add, Int.natCast_mul, Int.one_mul]
  rw [hnum]
  exact Rat.divInt_mul_left (a := (2 : Int)) (n := ((T - 1 : Nat) : Int))
    (d := ((2 * T : Nat) : Int)) hz2

theorem rat_sub_same (a b c : Nat) (hc : 0 < c) (hle : b ≤ a) :
    ((a : Rat) / (c : Rat)) - ((b : Rat) / (c : Rat)) =
      (((a - b : Nat) : Rat) / (c : Rat)) := by
  have hc0 : (c : Int) ≠ 0 := fun hzero => Nat.ne_of_gt hc (Int.ofNat_eq_zero.mp hzero)
  have ha : (a : Rat) / (c : Rat) = Rat.divInt (a : Int) (c : Int) :=
    (Rat.divInt_eq_div (a : Int) (c : Int)).symm
  have hb : (b : Rat) / (c : Rat) = Rat.divInt (b : Int) (c : Int) :=
    (Rat.divInt_eq_div (b : Int) (c : Int)).symm
  have hd : (((a - b : Nat) : Rat) / (c : Rat)) =
      Rat.divInt ((a - b : Nat) : Int) (c : Int) :=
    (Rat.divInt_eq_div ((a - b : Nat) : Int) (c : Int)).symm
  rw [ha, hb, hd, Rat.divInt_sub_divInt _ _ hc0 hc0]
  have hcast : (a : Int) - (b : Int) = ((a - b : Nat) : Int) := (Int.natCast_sub hle).symm
  have hnum : (a : Int) * (c : Int) - (b : Int) * (c : Int) =
      ((a - b : Nat) : Int) * (c : Int) := by
    rw [← hcast]
    exact (Int.sub_mul (a : Int) (b : Int) (c : Int)).symm
  rw [hnum]
  exact Rat.divInt_mul_right (a := (c : Int)) (n := ((a - b : Nat) : Int)) (d := (c : Int)) hc0

/-- On an even number of odd inputs, both shares are exactly `1/2`. -/
theorem shares_equal_half (T : Nat) (hT : 0 < T) (h : T % 2 = 0) :
    ((countPlus T : Rat) / (T : Rat)) = (1 : Rat) / 2 ∧
      ((countMinus T : Rat) / (T : Rat)) = (1 : Rat) / 2 := by
  have hp : 2 * countPlus T = T := by
    have hd := countPlus_double T
    rw [h, Nat.add_zero] at hd
    exact hd
  have hm : 2 * countMinus T = T := by
    have hd := countMinus_double T
    rw [h, Nat.sub_zero] at hd
    exact hd
  constructor
  · rw [rat_share (countPlus T) T T hT hp]
    exact half_cancel T hT
  · rw [rat_share (countMinus T) T T hT hm]
    exact half_cancel T hT

/-- On an odd number of odd inputs, the `3n+1` share is `1/2 + 1/(2T)`. -/
theorem plus_share_above_half (T : Nat) (hT : 0 < T) (h : T % 2 = 1) :
    ((countPlus T : Rat) / (T : Rat)) =
      (1 : Rat) / 2 + (1 : Rat) / ((2 * T : Nat) : Rat) := by
  have hp : 2 * countPlus T = T + 1 := by
    have hd := countPlus_double T
    rw [h] at hd
    exact hd
  rw [rat_share (countPlus T) (T + 1) T hT hp]
  exact (half_plus T hT).symm

/-- On an odd number of odd inputs, the `3n−1` share is `1/2 − 1/(2T)`. -/
theorem minus_share_below_half (T : Nat) (hT : 0 < T) (h : T % 2 = 1) :
    ((countMinus T : Rat) / (T : Rat)) =
      (1 : Rat) / 2 - (1 : Rat) / ((2 * T : Nat) : Rat) := by
  have hm : 2 * countMinus T = T - 1 := by
    have hd := countMinus_double T
    rw [h] at hd
    exact hd
  rw [rat_share (countMinus T) (T - 1) T hT hm]
  exact (half_minus T hT).symm

/-- The shares differ by `(T % 2) / T`, which is `0` or `1/T`. -/
theorem share_difference (T : Nat) (hT : 0 < T) :
    ((countPlus T : Rat) / (T : Rat)) - ((countMinus T : Rat) / (T : Rat)) =
      (((T % 2 : Nat) : Rat) / (T : Rat)) := by
  have hle : countMinus T ≤ countPlus T := by
    rw [counts_differ]
    omega
  have hsub : countPlus T - countMinus T = T % 2 := by
    rw [counts_differ]
    exact Nat.add_sub_cancel_left _ _
  rw [rat_sub_same (countPlus T) (countMinus T) T hT hle, hsub]

/-- Successive terms on the ray through 5 differ by one extra factor of 2. -/
theorem five_ray_gap (N : Nat) : 5 * 2 ^ (N + 1) - 5 * 2 ^ N = 5 * 2 ^ N := by
  have : 5 * 2 ^ (N + 1) = 5 * 2 ^ N + 5 * 2 ^ N := by
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
  rw [this]
  exact Nat.add_sub_cancel_left (5 * 2 ^ N) (5 * 2 ^ N)

/-- A point on the ray through 5 and the point on the ray through 17 differ by `12 · 2^N`. -/
theorem basin_gap (N : Nat) : 17 * 2 ^ N - 5 * 2 ^ N = 12 * 2 ^ N := by
  have hsum : 17 * 2 ^ N = 5 * 2 ^ N + 12 * 2 ^ N := by
    have : (5 + 12) * 2 ^ N = 5 * 2 ^ N + 12 * 2 ^ N := Nat.add_mul 5 12 (2 ^ N)
    simpa using this
  rw [hsum]
  exact Nat.add_sub_cancel_left (5 * 2 ^ N) (12 * 2 ^ N)

/-- The share difference is at most `1/T`, while both separation gaps exceed `T`. -/
theorem shares_support_separation (T : Nat) (hT : 0 < T) :
    ((countPlus T : Rat) / (T : Rat)) - ((countMinus T : Rat) / (T : Rat)) =
        (((T % 2 : Nat) : Rat) / (T : Rat)) ∧
      5 * 2 ^ (T + 1) - 5 * 2 ^ T = 5 * 2 ^ T ∧
      17 * 2 ^ T - 5 * 2 ^ T = 12 * 2 ^ T ∧
      T < 5 * 2 ^ (T + 1) - 5 * 2 ^ T ∧
      T < 17 * 2 ^ T - 5 * 2 ^ T := by
  refine ⟨share_difference T hT, five_ray_gap T, basin_gap T, ?_, ?_⟩
  · rw [five_ray_gap]
    exact nat_lt_five_pow T
  · rw [basin_gap]
    exact Nat.lt_trans (nat_lt_five_pow T)
      (Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos T))

/-- Successive terms on the ray through 5 stand arbitrarily far apart, and neither reaches 1. -/
theorem five_ray_infinitely_separated (N : Nat) :
    ∃ a b, misses a ∧ misses b ∧ reaches a 5 ∧ reaches b 5 ∧ a < b ∧ N < b - a := by
  refine ⟨5 * 2 ^ N, 5 * 2 ^ (N + 1), five_ray_misses N, five_ray_misses (N + 1),
    five_ray_reaches N, five_ray_reaches (N + 1), ?_, ?_⟩
  · have hpos : 0 < 5 * 2 ^ N :=
      (Nat.mul_pos_iff_of_pos_left (by decide : 0 < 5)).mpr (Nat.two_pow_pos N)
    have : 5 * 2 ^ (N + 1) = 5 * 2 ^ N + 5 * 2 ^ N := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    rw [this]
    exact Nat.lt_add_of_pos_right hpos
  · rw [five_ray_gap]
    exact nat_lt_five_pow N

/-- A number headed for 5 and a number headed for 17 can lie arbitrarily far apart. -/
theorem basins_infinitely_separated (N : Nat) :
    ∃ a b,
      misses a ∧ misses b ∧ reaches a 5 ∧ reaches b 17 ∧
        N < a ∧ N < b ∧ N < b - a := by
  refine ⟨5 * 2 ^ N, 17 * 2 ^ N, five_ray_misses N, seventeen_ray_misses N,
    five_ray_reaches N, seventeen_ray_reaches N, nat_lt_five_pow N, ?_, ?_⟩
  · have hlt : 5 * 2 ^ N < 17 * 2 ^ N :=
      Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos N)
    exact Nat.lt_trans (nat_lt_five_pow N) hlt
  · rw [basin_gap]
    have h5 : N < 5 * 2 ^ N := nat_lt_five_pow N
    have hlt : 5 * 2 ^ N < 12 * 2 ^ N :=
      Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos N)
    exact Nat.lt_trans h5 hlt

end CollatzMinus
