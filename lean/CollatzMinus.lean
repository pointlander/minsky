/-
The 3n−1 step: halve an even number, send an odd number to 3n−1.

Two cycles avoid 1:
`5 → 14 → 7 → 20 → 10 → 5` and the 18-cycle through 17.
Every `5 · 2^k` falls onto the first, and every `17 · 2^k` falls onto the second,
so none of these numbers reaches 1.

The two families are disjoint. Inside each family, and between the families,
the gaps exceed every bound. The numbers that miss 1 get infinitely separated.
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
  · have hgap : 5 * 2 ^ (N + 1) - 5 * 2 ^ N = 5 * 2 ^ N := by
      have : 5 * 2 ^ (N + 1) = 5 * 2 ^ N + 5 * 2 ^ N := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
      rw [this]
      exact Nat.add_sub_cancel_left (5 * 2 ^ N) (5 * 2 ^ N)
    rw [hgap]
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
  · have hsum : 17 * 2 ^ N = 5 * 2 ^ N + 12 * 2 ^ N := by
      have : (5 + 12) * 2 ^ N = 5 * 2 ^ N + 12 * 2 ^ N := Nat.add_mul 5 12 (2 ^ N)
      simpa using this
    have hgap : 17 * 2 ^ N - 5 * 2 ^ N = 12 * 2 ^ N := by
      rw [hsum]
      exact Nat.add_sub_cancel_left (5 * 2 ^ N) (12 * 2 ^ N)
    rw [hgap]
    have h5 : N < 5 * 2 ^ N := nat_lt_five_pow N
    have hlt : 5 * 2 ^ N < 12 * 2 ^ N :=
      Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos N)
    exact Nat.lt_trans h5 hlt

end CollatzMinus
