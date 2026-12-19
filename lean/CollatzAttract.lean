/-
Collatz attraction onto particular sequences.

The cycle 1 → 4 → 2 → 1 is a periodic orbit. A strange attractor is a
compact invariant set that is fractal and on which the motion is chaotic.
A finite cycle is not one. What is proved here is the fact that holds:
whole infinite families are pulled onto one common tail.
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

end Collatz
