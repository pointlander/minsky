/-
Collatz attraction onto particular sequences.

The cycle 1 → 4 → 2 → 1 is a periodic orbit. A strange attractor is a
compact invariant set that is fractal and on which the motion is chaotic.
A finite cycle is not one. What is proved here is the fact that holds:
whole infinite families are pulled onto one common tail.

Every positive integer up to 10^9 reaches 1. So does every product of one
of those integers with a power of two, and so does every integer that
reaches any positive integer up to 10^9.
-/

namespace Collatz

/-- One unaccelerated Collatz step. An odd input goes to `3n+1`. -/
def step (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- `k` applications of `step`, the first application on the outside. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iter k (step n)

/-- Some iterate of `step` carries `a` to `b`. -/
def reaches (a b : Nat) : Prop :=
  ∃ k : Nat, iter k a = b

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

theorem step_odd (t : Nat) (hodd : t % 2 = 1) : step t = 3 * t + 1 := by
  have hne : t % 2 ≠ 0 := by
    intro h
    have : (1 : Nat) = 0 := by rw [← hodd, h]
    exact Nat.one_ne_zero this
  simp [step, hne]

theorem reaches_of_step {n b : Nat} (h : reaches (step n) b) : reaches n b := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, by simpa [iter] using hk⟩

theorem reaches_trans {a b c : Nat} (hab : reaches a b) (hbc : reaches b c) : reaches a c := by
  obtain ⟨k, hk⟩ := hab
  obtain ⟨m, hm⟩ := hbc
  refine ⟨k + m, ?_⟩
  rw [iter_add, hk, hm]

/-- After `k` steps, `m * 2^k` has been divided down to `m`. The tail is the sequence of `m`. -/
theorem halve_pow (m k : Nat) : iter k (m * 2 ^ k) = m := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    rw [Nat.pow_succ]
    have : m * (2 ^ k * 2) = m * 2 ^ k * 2 := by rw [← Nat.mul_assoc]
    rw [this]
    simp only [iter, step_mul_two]
    exact ih

theorem reaches_one_of_kernel {m : Nat} (h : reaches m 1) (k : Nat) :
    reaches (m * 2 ^ k) 1 :=
  reaches_trans ⟨k, halve_pow m k⟩ h

/-- The pure halving sequence: `2^k` reaches 1 in `k` steps. -/
theorem two_pow_reaches_one (k : Nat) : reaches (2 ^ k) 1 := by
  have h : reaches 1 1 := ⟨0, by simp [iter]⟩
  simpa using reaches_one_of_kernel h k

theorem cycle_forward : step 1 = 4 ∧ step 4 = 2 ∧ step 2 = 1 := by
  decide

/-- Every `4s+1` is odd, and three steps carry it onto the number `3s+1`. -/
theorem class_four_s_plus_one (s : Nat) : iter 3 (4 * s + 1) = 3 * s + 1 := by
  have hodd : (4 * s + 1) % 2 = 1 := by
    have heven : 4 * s % 2 = 0 := by
      have : 4 * s = 2 * (2 * s) := by
        rw [show (4 : Nat) = 2 * 2 from rfl, Nat.mul_assoc]
      rw [this]
      exact Nat.mul_mod_right 2 (2 * s)
    rw [Nat.add_mod, heven, Nat.zero_add, Nat.mod_mod]
  have h1 : step (4 * s + 1) = 12 * s + 4 := by
    rw [step_odd _ hodd]
    omega
  have h2 : step (12 * s + 4) = 6 * s + 2 := by
    have : 12 * s + 4 = (6 * s + 2) * 2 := by omega
    rw [this, step_mul_two]
  have h3 : step (6 * s + 2) = 3 * s + 1 := by
    have : 6 * s + 2 = (3 * s + 1) * 2 := by omega
    rw [this, step_mul_two]
  simp only [iter, h1, h2, h3]

/-- `5` falls onto the particular sequence `16, 8, 4, 2, 1`. -/
theorem five_sequence :
    step 5 = 16 ∧ step 16 = 8 ∧ step 8 = 4 ∧ step 4 = 2 ∧ step 2 = 1 := by
  decide

theorem five_reaches_one : reaches 5 1 :=
  ⟨5, by decide⟩

/-- Every `5 * 2^k` meets `5` and then follows `16, 8, 4, 2, 1`. -/
theorem five_ray (k : Nat) : iter k (5 * 2 ^ k) = 5 :=
  halve_pow 5 k

theorem five_ray_reaches_one (k : Nat) : reaches (5 * 2 ^ k) 1 :=
  reaches_one_of_kernel five_reaches_one k

/-- `3` meets the sequence of `5` in two steps: `3 → 10 → 5`. -/
theorem three_meets_five : iter 2 3 = 5 := by
  decide

theorem three_reaches_one : reaches 3 1 :=
  reaches_trans ⟨2, three_meets_five⟩ five_reaches_one

theorem three_ray_reaches_one (k : Nat) : reaches (3 * 2 ^ k) 1 :=
  reaches_one_of_kernel three_reaches_one k

/-- `6` meets `3` in one step, and the tail of `5` three steps later. -/
theorem six_meets_three : step 6 = 3 := by
  decide

theorem six_meets_five : iter 3 6 = 5 := by
  decide

/-- True when a positive iterate of `n` is strictly below `target`, within `fuel` steps. -/
def dropsBelow (fuel target n : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    let m := step n
    if m = 0 then false
    else if m < target then true
    else dropsBelow fuel target m

/-- Checks `n`, `n + 4`, `n + 8`, … up through `bound`. -/
def allDrop (fuel n bound : Nat) : Bool :=
  if bound < n then true
  else if dropsBelow fuel n n then allDrop fuel (n + 4) bound else false
termination_by bound + 1 - n

theorem dropsBelow_reaches (fuel target n : Nat) (h : dropsBelow fuel target n = true) :
    ∃ m, 0 < m ∧ m < target ∧ reaches n m := by
  induction fuel generalizing n with
  | zero => simp [dropsBelow] at h
  | succ fuel ih =>
    rw [dropsBelow] at h
    by_cases hz : step n = 0
    · simp [hz] at h
    · by_cases hlt : step n < target
      · simp [hz, hlt] at h
        exact ⟨step n, by omega, hlt, ⟨1, by simp [iter]⟩⟩
      · simp [hz, hlt] at h
        obtain ⟨m, hm0, hm, hr⟩ := ih (step n) h
        exact ⟨m, hm0, hm, reaches_of_step hr⟩

theorem allDrop_drops (fuel start bound m : Nat)
    (h : allDrop fuel start bound = true)
    (hlo : start ≤ m) (hle : m ≤ bound) (hmod : (m - start) % 4 = 0) :
    dropsBelow fuel m m = true := by
  rw [allDrop] at h
  by_cases hge : bound < start
  · omega
  · simp only [hge, ite_false] at h
    by_cases hd : dropsBelow fuel start start = true
    · simp only [hd, ite_true] at h
      by_cases hm : m = start
      · simpa [hm] using hd
      · exact allDrop_drops fuel (start + 4) bound m h (by omega) hle (by omega)
    · simp only [hd] at h
      cases h
termination_by bound + 1 - start
decreasing_by
  omega

/-
An even number halves. Every `4s+1` greater than 1 reaches the smaller number
`3s+1` in three steps. The numbers that remain are congruent to 3 mod 4.
Up to 10^9, the longest such descent has 644 steps, at 217740015.
The certificate is evaluated by compiling `allDrop` and running it.
-/
theorem reaches_one_of_drop_certificate
    (fuel bound : Nat) (hcert : allDrop fuel 3 bound = true)
    (n : Nat) (h0 : 0 < n) (hle : n ≤ bound) : reaches n 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases heven : n % 2 = 0
    · have hlt : n / 2 < n := Nat.div_lt_self h0 (by decide)
      have hpos : 0 < n / 2 := Nat.div_pos_iff.mpr ⟨by decide, by omega⟩
      exact reaches_of_step <| by
        simpa [step, heven] using ih (n / 2) hlt hpos (by omega)
    · by_cases hone : n = 1
      · exact ⟨0, by simp [iter, hone]⟩
      · by_cases hmod : n % 4 = 1
        · have hs : n = 4 * (n / 4) + 1 := by omega
          have hsmall : 3 * (n / 4) + 1 < n := by omega
          have hpos : 0 < 3 * (n / 4) + 1 := by omega
          have hrec := ih (3 * (n / 4) + 1) hsmall hpos (by omega)
          have hiter := class_four_s_plus_one (n / 4)
          rw [← hs] at hiter
          exact reaches_trans ⟨3, hiter⟩ hrec
        · have hdrop :=
            allDrop_drops fuel 3 bound n hcert (by omega) hle (by omega)
          obtain ⟨m, hm0, hm, hr⟩ := dropsBelow_reaches fuel n n hdrop
          exact reaches_trans hr (ih m hm hm0 (by omega))

theorem le_billion_drops : allDrop 644 3 (10 ^ 9) = true := by
  native_decide

theorem positive_le_billion_reaches_one (n : Nat) (h0 : 0 < n) (hle : n ≤ 10 ^ 9) :
    reaches n 1 :=
  reaches_one_of_drop_certificate 644 (10 ^ 9) le_billion_drops n h0 hle

theorem le_billion_ray_reaches_one (n k : Nat) (h0 : 0 < n) (hle : n ≤ 10 ^ 9) :
    reaches (n * 2 ^ k) 1 :=
  reaches_one_of_kernel (positive_le_billion_reaches_one n h0 hle) k

theorem reaches_one_through_le_billion {a n : Nat} (h0 : 0 < n) (hle : n ≤ 10 ^ 9)
    (h : reaches a n) : reaches a 1 :=
  reaches_trans h (positive_le_billion_reaches_one n h0 hle)

/-- `4s+1` reaches 1 whenever `3s+1` does. Three steps carry the first onto the second. -/
theorem class_four_reaches_one {s : Nat} (h : reaches (3 * s + 1) 1) :
    reaches (4 * s + 1) 1 :=
  reaches_trans ⟨3, class_four_s_plus_one s⟩ h

/-- `1025` meets `769` in three steps. -/
theorem reaches_1025 : reaches 1025 1 := by
  have h : iter 3 1025 = 769 := by decide
  exact reaches_one_through_le_billion (by omega) (by omega) ⟨3, h⟩

/-- `1365 = 4 * 341 + 1` meets `2^10` by the `4s+1` rule. -/
theorem reaches_1365 : reaches 1365 1 := by
  have h : 3 * 341 + 1 = 2 ^ 10 := by omega
  have hpow : reaches (2 ^ 10) 1 := two_pow_reaches_one 10
  rw [← h] at hpow
  have : reaches (4 * 341 + 1) 1 := class_four_reaches_one hpow
  have hnum : 4 * 341 + 1 = 1365 := by omega
  rwa [hnum] at this

end Collatz
