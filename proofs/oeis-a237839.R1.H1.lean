import OMAReductions.R_oeis_a237839_R1

-- Credit: @gmakoso
-- Finite witness certificate for Zhi-Wei Sun's A237839 conjecture.
namespace TwinSample

open OMA.S_oeis_a237839

def divisorsToTry : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]

theorem small_factors : ∀ i : Fin 81, i.val.Prime → i.val ∈ divisorsToTry := by decide +kernel

def primeTest (n : ℕ) : Bool :=
  if n < 6561 then
    decide (2 ≤ n) && divisorsToTry.all (fun d => n == d || n % d != 0)
  else decide n.Prime

theorem primeTest_spec (n : ℕ) : primeTest n = true ↔ n.Prime := by
  unfold primeTest
  split_ifs with hn
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      beq_iff_eq, bne_iff_ne]
    constructor
    · rintro ⟨ht, h⟩
      by_contra hc
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hc
      have hb : n.minFac < 81 := by nlinarith
      have hd := h _ (small_factors ⟨n.minFac, hb⟩ (Nat.minFac_prime (by omega)))
      exact hd.elim (fun he => hc (he.symm ▸ Nat.minFac_prime (by omega : n ≠ 1)))
        (fun he => he (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)))
    · intro hp
      refine ⟨hp.two_le, ?_⟩
      intro d hd
      by_cases he : n % d = 0
      · have hd1 : d ≠ 1 := by
          intro heq
          subst d
          exact (by decide : 1 ∉ divisorsToTry) hd
        exact Or.inl (((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he)).resolve_left hd1).symm
      · exact Or.inr he
  · simp


def twinCountBelow (x : ℕ) : ℕ :=
  Nat.count (fun p : ℕ => (primeTest p && primeTest (p + 2)) = true) x

def segment (start len : ℕ) : ℕ :=
  Nat.count (fun i : ℕ => (primeTest (start + i) && primeTest (start + i + 2)) = true) len

theorem prefix_add (x len : ℕ) : twinCountBelow (x + len) = twinCountBelow x + segment x len :=
  Nat.count_add _ _ _

-- Prefix counts at multiples of 64. Each adjacent difference is checked below.
def block (i : ℕ) : ℕ :=
  ([0, 7, 10, 14, 17, 20, 21, 23, 24, 26, 28, 30, 30, 33, 35, 35, 36,
    39, 41, 41, 43, 46, 46, 48, 50, 50, 52, 55, 56, 56, 58, 60, 62, 65,
    67, 68, 69, 71, 72, 72, 73, 74, 76, 78, 80, 80, 80, 82, 82, 83, 84,
    86, 87, 91, 91, 93, 97, 97, 98, 99, 100, 101, 103, 105, 107, 109, 110, 114,
    115, 115, 116, 118, 119, 121, 122, 124, 124, 124, 126, 128, 129, 129, 130, 131, 131,
    132, 135, 136, 136, 139, 140, 140, 143, 143, 143, 143, 145, 146, 147, 148, 149] : List ℕ).getD i 0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem adjacent (i : Fin 100) :
    block (i.val + 1) = block i.val + segment (64 * i.val) 64 := by
  exact (by decide +kernel : ∀ i : Fin 100,
    block (i.val + 1) = block i.val + segment (64 * i.val) 64) i

theorem block_eq (i : ℕ) (hi : i ≤ 100) : twinCountBelow (64 * i) = block i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [Nat.mul_succ, prefix_add, ih (by omega)]
    exact (adjacent ⟨i, by omega⟩).symm

def sample (x : ℕ) : ℕ :=
  block ((x+1)/64) + segment (64*((x+1)/64)) ((x+1)%64)

theorem sample_eq (x : ℕ) (h : (x+1)/64 ≤ 100) : T x = sample x := by
  calc
    T x = twinCountBelow (x+1) := by
      simp only [T, twinCountBelow, Nat.count_eq_card_filter_range, Bool.and_eq_true, primeTest_spec]
    _ = twinCountBelow (64 * ((x+1)/64) + (x+1)%64) := congrArg _ (Nat.div_add_mod _ _).symm
    _ = sample x := by rw [prefix_add, block_eq _ h]; rfl

-- The first index certifies positivity. The second certifies a second member
-- whenever n lies outside the five possible singleton indices.
def first (i : ℕ) : ℕ :=
  ([3, 3, 2, 2, 2, 4, 3, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2,
    7, 11, 6, 6, 10, 10, 9, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 6, 6, 6, 6, 26, 3, 3, 3, 3, 5, 5, 5, 5, 12,
    21, 21, 21, 20, 11, 4, 4, 4, 4, 4, 4, 4, 4, 17, 2, 2, 2,
    2, 2, 2, 16, 16, 15, 15, 15, 3, 3, 3, 3, 3, 3, 3, 3, 3,
    3, 13, 13, 7, 7, 7, 25, 12, 12, 12, 12, 12, 12, 12, 23, 62] : List ℕ).getD i 0

def second (i : ℕ) : ℕ :=
  ([4, 0, 5, 5, 4, 0, 4, 3, 3, 3, 10, 2, 2, 15, 8, 13, 7,
    12, 12, 11, 10, 0, 25, 24, 9, 5, 8, 8, 8, 8, 19, 4, 4, 4,
    7, 30, 6, 16, 28, 15, 27, 27, 14, 14, 5, 5, 13, 23, 23, 22, 22,
    22, 42, 34, 21, 20, 20, 19, 19, 19, 18, 10, 18, 18, 18, 17, 17, 17,
    9, 9, 16, 52, 31, 0, 30, 30, 15, 8, 8, 14, 14, 14, 14, 14, 22,
    13, 26, 26, 13, 13, 13, 41, 67, 20, 24, 24, 39, 63, 19, 38, 0] : List ℕ).getD i 0

def good (n k : ℕ) : Bool :=
  decide (1 ≤ k ∧ k ≤ n ∧ (k*n+1)/64 ≤ 100 ∧
    (sample (k*n)).Prime ∧ (sample (k*n) + 2).Prime)

def exceptional (n : ℕ) : Bool :=
  decide (n ∈ ({5, 9, 25, 77, 104} : Finset ℕ))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem witnesses : ∀ i : Fin 101,
    good (i.val + 4) (first i.val) = true ∧
    (exceptional (i.val + 4) = true ∨
      (first i.val ≠ second i.val ∧ good (i.val + 4) (second i.val) = true)) := by
  decide +kernel

theorem mem_of_good {n k : ℕ} (h : good n k = true) :
    k ∈ (Finset.Icc 1 n).filter (fun j => (T (j*n)).Prime ∧ (T (j*n)+2).Prime) := by
  unfold good at h
  obtain ⟨hk, hkn, bound, hp, hq⟩ := of_decide_eq_true h
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, hkn⟩, by
    rw [sample_eq _ bound]
    exact ⟨hp, hq⟩⟩

end TwinSample

open OMA.S_oeis_a237839 TwinSample

theorem OMA.solution : OMA.R_oeis_a237839_R1.H1 := by
  intro n hn hN
  let i : Fin 101 := ⟨n - 4, by omega⟩
  have hi : i.val + 4 = n := by dsimp [i]; omega
  obtain ⟨one, rest⟩ := witnesses i
  rw [hi] at one rest
  have h₁ := mem_of_good one
  refine ⟨Finset.card_pos.mpr ⟨_, h₁⟩, ?_⟩
  intro h
  rcases rest with he | ⟨hne, ht⟩
  · exact of_decide_eq_true he
  · have h₂ := Finset.one_lt_card.mpr ⟨_, h₁, _, mem_of_good ht, hne⟩
    change 1 < a n at h₂
    omega
