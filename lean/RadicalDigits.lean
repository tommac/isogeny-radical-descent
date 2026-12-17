module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Ring
/-! Bounded tame digits and finite Frobenius orbits.
The arithmetic and representation-theoretic hypotheses producing the characters,
digit restrictions, and stable sets of eigenvalues are outside this module. -/
@[expose] public section
namespace RadicalDigits
open Finset

def repunit (p s : ℕ) := ∑ i ∈ range s, p^i
def value (p s : ℕ) (e : ℕ → ℕ) := ∑ i ∈ range s, e i * p^i
def binary (s : ℕ) (e : ℕ → ℕ) := ∀ i < s, e i = 0 ∨ e i = 1

variable {p s D : ℕ} {e : ℕ → ℕ}

theorem repunit_succ (p s : ℕ) :
    repunit p (s+1) = 1 + p * repunit p s := by
  unfold repunit
  rw [sum_range_succ', pow_zero, add_comm, mul_sum]
  exact congrArg (1 + ·) (sum_congr rfl fun i _ => pow_succ' p i)

theorem value_succ (p s : ℕ) (e : ℕ → ℕ) :
    value p (s+1) e = e 0 + p * value p s (fun i => e (i+1)) := by
  unfold value
  rw [sum_range_succ', pow_zero, mul_one, add_comm, mul_sum]
  apply congrArg (e 0 + ·)
  exact sum_congr rfl fun i _ => by rw [pow_succ]; ring

theorem value_le (p : ℕ) (he : binary s e) : value p s e ≤ repunit p s := by
  apply sum_le_sum
  intro i hi
  rcases he i (mem_range.mp hi) with h|h <;> simp [h]

/-- Compare the least significant digit of two scalar multiples. -/
theorem low_digit {k : ℕ}
    (h : D * value p (s+1) e = k * repunit p (s+1)) :
    D * e 0 % p = k % p := by
  rw [value_succ, repunit_succ, mul_add, mul_add k, mul_one, mul_left_comm D p,
    mul_left_comm k p] at h
  have hh := congrArg (fun n => n % p) h
  simpa only [Nat.add_mul_mod_self_left] using hh

/-- The endpoint D = p is allowed. No primality assumption on the
base is needed. In the manuscript's range p > D+1 this applies directly. -/
theorem binary_rigidity (he : binary s e) (hD : 0 < D) (hp : D ≤ p)
    (hdiv : repunit p s ∣ D * value p s e) :
    value p s e = 0 ∨ value p s e = repunit p s := by
  cases s with
  | zero => simp [value]
  | succ s =>
    obtain ⟨k,hk⟩ := hdiv
    rw [mul_comm _ k] at hk
    have hs : 0 < repunit p (s+1) := by rw [repunit_succ]; omega
    have hle : k ≤ D :=
      Nat.le_of_mul_le_mul_right (hk.symm.trans_le (Nat.mul_le_mul_left D (value_le p he))) hs
    have halt : k = 0 ∨ k = D := by
      rcases hle.eq_or_lt with h|h
      · exact Or.inr h
      have hmod := low_digit hk
      rw [Nat.mod_eq_of_lt (h.trans_le hp)] at hmod
      rcases he 0 (by omega) with h0|h0
      · simp [h0] at hmod
        exact Or.inl hmod.symm
      · rw [h0,mul_one] at hmod
        rcases hp.eq_or_lt with rfl|hlt
        · rw [Nat.mod_self] at hmod
          exact Or.inl hmod.symm
        · rw [Nat.mod_eq_of_lt hlt] at hmod
          exact Or.inr hmod.symm
    rcases halt with h|h
    · rw [h,zero_mul] at hk
      exact Or.inl ((Nat.mul_eq_zero.mp hk).resolve_left hD.ne')
    · rw [h] at hk
      exact Or.inr (Nat.eq_of_mul_eq_mul_left hD hk)

theorem all_digits (he : binary s e) (hD : 0 < D) (hp : D ≤ p)
    (hdiv : repunit p s ∣ D * value p s e) :
    (∀ i < s, e i = 0) ∨ (∀ i < s, e i = 1) := by
  have hp' : 0 < p := hD.trans_le hp
  rcases binary_rigidity he hD hp hdiv with h|h
  · left
    intro i hi
    have hh : e i * p^i = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h i (mem_range.mpr hi)
    exact (Nat.mul_eq_zero.mp hh).resolve_right (Nat.pow_pos hp').ne'
  · right
    have hle (i : ℕ) (hi : i ∈ range s) : e i * p^i ≤ p^i := by
      rcases he i (mem_range.mp hi) with h|h <;> simp [h]
    intro i hi
    have hh := (sum_eq_sum_iff_of_le hle).mp h i (mem_range.mpr hi)
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp') (hh.trans (one_mul _).symm)

/-- Sharpness of the uniform bound. The two-digit string (1,0)
already defeats D = p+1 for every positive base p. -/
theorem next_multiplier_fails (hp : 0 < p) :
    ∃ e, binary 2 e ∧ repunit p 2 ∣ (p+1) * value p 2 e ∧
      value p 2 e ≠ 0 ∧ value p 2 e ≠ repunit p 2 := by
  refine ⟨fun i => if i = 0 then 1 else 0, ?_, ?_⟩
  · intro i _
    by_cases h : i = 0 <;> simp [h]
  · simp [value, repunit, sum_range_succ, add_comm, hp.ne']

theorem repunit_mul (hp : 1 < p) (s : ℕ) :
    repunit p s * (p-1) = p^s - 1 := by
  have h := geom_sum_mul_add (p-1) s
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
  unfold repunit
  omega

section Characters
variable {G : Type*} [GroupWithZero G] {z : G} {Q j : ℕ}

/-- A periodic nonzero eigenvalue is a root of unity. -/
theorem fixed_power_iff (hz : z ≠ 0) (hQ : 0 < Q) :
    z ^ Q = z ↔ z ^ (Q-1) = 1 := by
  rw [pow_sub₀ z hz hQ, pow_one, mul_inv_eq_one₀ hz]

theorem orbit_order (hz : z ≠ 0) (hQ : 0 < Q) (hf : z ^ (Q^j) = z) :
    orderOf z ∣ Q^j - 1 :=
  orderOf_dvd_iff_pow_eq_one.mpr ((fixed_power_iff hz (Nat.pow_pos hQ)).mp hf)

/-- For a generator of order p^s−1, being fixed by the p-power
map is precisely the divisibility condition on its exponent. -/
theorem character_fixed_iff (hp : 1 < p) (hz : z ≠ 0)
    (hord : orderOf z = p^s-1) (a : ℕ) :
    (z^a)^p = z^a ↔ repunit p s ∣ a := by
  rw [fixed_power_iff (pow_ne_zero _ hz) (by omega : 0 < p),
      ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hord, ← repunit_mul hp,
      Nat.mul_dvd_mul_iff_right (by omega : 0 < p - 1)]

theorem character_rigidity (hp : 1 < p) (hz : z ≠ 0)
    (hord : orderOf z = p^s-1) (he : binary s e) (hD : 0 < D) (hDp : D ≤ p)
    (hf : ((z ^ value p s e)^D)^p = (z ^ value p s e)^D) :
    (∀ i < s, e i = 0) ∨ (∀ i < s, e i = 1) := by
  rw [← pow_mul' z D (value p s e), character_fixed_iff hp hz hord] at hf
  exact all_digits he hD hDp hf

theorem power_orbit_mem {S : Finset G} (hS : ∀ x ∈ S, x^Q ∈ S)
    (hx : z ∈ S) (n : ℕ) : z ^ (Q^n) ∈ S := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ, pow_mul]
    exact hS _ ih

theorem cancel_orbit {S : Finset G} (hS : ∀ x ∈ S, x^Q ∈ S)
    (hi : Set.InjOn (fun x => x^Q) (S : Set G)) {x y : G}
    (hx : x ∈ S) (hy : y ∈ S) (n : ℕ) (he : x^(Q^n) = y^(Q^n)) : x = y := by
  induction n with
  | zero => simpa using he
  | succ n ih =>
    rw [pow_succ, pow_mul, pow_mul] at he
    exact ih (hi (power_orbit_mem hS hx n) (power_orbit_mem hS hy n) he)

/-- A finite set on which Q-th powering is injective and stable
contains a periodic orbit of length at most its cardinality through z. -/
theorem bounded_period {S : Finset G} (hS : ∀ x ∈ S, x^Q ∈ S)
    (hi : Set.InjOn (fun x => x^Q) (S : Set G)) (hx : z ∈ S) :
    ∃ j : ℕ, 0 < j ∧ j ≤ S.card ∧ z^(Q^j) = z := by
  have hm : Set.MapsTo (fun i : ℕ => z ^ (Q^i)) (range (S.card+1) : Set ℕ) (S : Set G) :=
    fun i _ => power_orbit_mem hS hx i
  obtain ⟨i,hi',j,hj',hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp : S.card < (range (S.card+1)).card) hm
  have hi'' := mem_range.mp hi'
  have hj'' := mem_range.mp hj'
  have hh (a b : ℕ) (hab : a < b) (hb : b ≤ S.card) (heq : z^(Q^a) = z^(Q^b)) :
      ∃ k : ℕ, 0 < k ∧ k ≤ S.card ∧ z^(Q^k) = z := by
    refine ⟨b-a,by omega,by omega,?_⟩
    apply cancel_orbit hS hi (power_orbit_mem hS hx (b-a)) hx a
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hab.le, heq]
  rcases lt_or_gt_of_ne hne with h|h
  · exact hh i j h (by omega) he
  · exact hh j i h (by omega) he.symm

theorem bounded_order {S : Finset G} (hS : ∀ x ∈ S, x^Q ∈ S)
    (hi : Set.InjOn (fun x => x^Q) (S : Set G)) (hx : z ∈ S)
    (hz : z ≠ 0) (hQ : 0 < Q) :
    ∃ j : ℕ, 0 < j ∧ j ≤ S.card ∧ orderOf z ∣ Q^j - 1 := by
  obtain ⟨k,hk,hb,h⟩ := bounded_period hS hi hx
  exact ⟨k,hk,hb,orbit_order hz hQ h⟩

/-- One exponent works for every orbit in every stable set of size ≤ d. -/
theorem uniform_order {S : Finset G} (hS : ∀ x ∈ S, x^Q ∈ S)
    (hi : Set.InjOn (fun x => x^Q) (S : Set G)) (hx : z ∈ S)
    (hz : z ≠ 0) (hQ : 0 < Q) {d : ℕ} (hd : S.card ≤ d) :
    orderOf z ∣ Q^d.factorial - 1 := by
  obtain ⟨k,hk,hb,h⟩ := bounded_order hS hi hx hz hQ
  exact h.trans (Nat.pow_sub_one_dvd_pow_sub_one Q (Nat.dvd_factorial hk (hb.trans hd)))

/-- A nontrivial prime-power eigenvalue from a prime ℓ ≥ Q^d cannot
occur on such a set. This uses the actual orbit length, avoiding d!. -/
theorem large_prime_trivial {S : Finset G} (hS : ∀ x ∈ S, x^Q ∈ S)
    (hi : Set.InjOn (fun x => x^Q) (S : Set G)) (hx : z ∈ S)
    (hz : z ≠ 0) (hQ : 1 < Q) {d : ℕ} (hd : S.card ≤ d)
    {ℓ n : ℕ} (hl : ℓ.Prime) (hlarge : Q^d ≤ ℓ) (hpow : z^(ℓ^n) = 1) : z = 1 := by
  obtain ⟨k,hk,hb,h⟩ := bounded_order hS hi hx hz (by omega : 0 < Q)
  have hpos := Nat.one_lt_pow hk.ne' hQ
  have hle := (Nat.pow_le_pow_right (by omega : 0 < Q) (hb.trans hd)).trans hlarge
  have hcop : ℓ.Coprime (Q^k-1) := hl.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hor := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hpow) h
  rw [(hcop.pow_left n).gcd_eq_one] at hor
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hor)

end Characters

/-- If D is large one need only bound its common part with the repunit. -/
theorem gcd_rigidity (he : binary s e) (hD : 0 < D)
    (hp : (repunit p s).gcd D ≤ p) (hdiv : repunit p s ∣ D * value p s e) :
    (∀ i < s, e i = 0) ∨ (∀ i < s, e i = 1) := by
  apply all_digits he (Nat.gcd_pos_of_pos_right _ hD) hp
  have hh := Nat.dvd_gcd (Nat.dvd_mul_right (repunit p s) (value p s e)) hdiv
  rwa [Nat.gcd_mul_right] at hh

section Stable
variable {G : Type*} [CommGroupWithZero G] {Q m : ℕ}

/-- Powering is injective on m-th roots of unity whenever its
exponent is prime to m. -/
theorem power_injective (hm : 0 < m) (hc : m.Coprime Q) {x y : G}
    (hx : x^m = 1) (hy : y^m = 1) (he : x^Q = y^Q) : x = y := by
  have hy' : y ≠ 0 := by
    intro h
    rw [h,zero_pow hm.ne'] at hy
    exact zero_ne_one hy
  have hu : (x/y)^m = 1 := by rw [div_pow,hx,hy,div_one]
  have hv : (x/y)^Q = 1 := by rw [div_pow,he,div_self (pow_ne_zero _ hy')]
  have h := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hu)
    (orderOf_dvd_iff_pow_eq_one.mpr hv)
  rw [hc.gcd_eq_one] at h
  exact (div_eq_one_iff_eq hy').mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp h))

/-- Stability alone suffices for prime-power roots when ℓ does not
divide Q. Other members of the set need not be nonzero or periodic. -/
theorem stable_exclusion {S : Finset G} (hS : ∀ x ∈ S, x^Q ∈ S)
    {z : G} (hx : z ∈ S) (hQ : 1 < Q) {d : ℕ} (hd : S.card ≤ d)
    {ℓ n : ℕ} (hl : ℓ.Prime) (hcop : ¬ ℓ ∣ Q)
    (hlarge : Q^d ≤ ℓ) (hpow : z^(ℓ^n) = 1) : z = 1 := by
  classical
  let U := S.filter (fun x => x^(ℓ^n) = 1)
  have hm : 0 < ℓ^n := Nat.pow_pos hl.pos
  have hz : z ≠ 0 := by
    intro h
    rw [h,zero_pow hm.ne'] at hpow
    exact zero_ne_one hpow
  have hu : ∀ x ∈ U, x^Q ∈ U := by
    intro x h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hS _ h₁,by rw [pow_right_comm,h₂,one_pow]⟩
  have hi : Set.InjOn (fun x => x^Q) (U : Set G) := by
    intro x h y k he
    exact power_injective hm ((hl.coprime_iff_not_dvd.mpr hcop).pow_left n)
      (mem_filter.mp h).2 (mem_filter.mp k).2 he
  exact large_prime_trivial hu hi (mem_filter.mpr ⟨hx,hpow⟩) hz hQ
    ((card_filter_le _ _).trans hd) hl hlarge hpow

end Stable
/-- Direct character-valued dichotomy. The bound is on gcd(S,D),
so even a very large multiplier is admissible when this gcd is small. -/
theorem character_dichotomy {G : Type*} [GroupWithZero G] {z : G}
    (hp : 1 < p) (hz : z ≠ 0) (hord : orderOf z = p^s-1)
    (he : binary s e) (hD : 0 < D) (hsmall : (repunit p s).gcd D ≤ p)
    (hf : ((z ^ value p s e)^D)^p = (z ^ value p s e)^D) :
    z ^ value p s e = 1 ∨ z ^ value p s e = z ^ repunit p s := by
  rw [← pow_mul' z D (value p s e), character_fixed_iff hp hz hord] at hf
  rcases gcd_rigidity he hD hsmall hf with ha|ha
  · left
    have h : value p s e = 0 := sum_eq_zero fun i hi => by rw [ha i (mem_range.mp hi), zero_mul]
    rw [h,pow_zero]
  · right
    have h : value p s e = repunit p s :=
      sum_congr rfl fun i hi => by rw [ha i (mem_range.mp hi), one_mul]
    rw [h]

section BoundedDigits
variable {j k : ℕ}

/- The following bounded-digit argument is related to Lemma 5.3 of
Lombardo and Szamuely, arXiv:2512.18759v3. Only the elementary arithmetic
of the digit string and a cyclic-character consequence are formalized. -/

theorem value_bound (p : ℕ) (he : ∀ i < s, e i ≤ j) :
    value p s e ≤ j * repunit p s := by
  unfold value repunit
  rw [mul_sum]
  exact sum_le_sum fun i hi => Nat.mul_le_mul_right _ (he i (mem_range.mp hi))

/-- Comparing the low digit suffices. The two endpoints of the quotient
interval also allow the borderline D*j = p. -/
theorem bounded_digits (he : ∀ i < s, e i ≤ j) (hD : 0 < D) (hp : D*j ≤ p)
    (hdiv : repunit p s ∣ D * value p s e) :
    ∃ k ≤ j, value p s e = k * repunit p s := by
  cases s with
  | zero => exact ⟨0,Nat.zero_le _,by simp [value]⟩
  | succ s =>
    obtain ⟨m,hm⟩ := hdiv
    rw [mul_comm _ m] at hm
    have hs : 0 < repunit p (s+1) := by rw [repunit_succ]; omega
    have hle : m ≤ D*j := by
      apply Nat.le_of_mul_le_mul_right _ hs
      rw [← hm, mul_assoc]
      exact Nat.mul_le_mul_left D (value_bound p he)
    rcases hle.eq_or_lt with h|h
    · rw [h, mul_assoc] at hm
      exact ⟨j,le_rfl,Nat.eq_of_mul_eq_mul_left hD hm⟩
    have hmod := low_digit hm
    rw [Nat.mod_eq_of_lt (h.trans_le hp)] at hmod
    have h₀ := he 0 (by omega)
    rcases ((Nat.mul_le_mul_left D h₀).trans hp).eq_or_lt with hh|hh
    · rw [hh,Nat.mod_self] at hmod
      rw [← hmod,zero_mul] at hm
      exact ⟨0,Nat.zero_le _,by rw [zero_mul]; exact (Nat.mul_eq_zero.mp hm).resolve_left hD.ne'⟩
    · rw [Nat.mod_eq_of_lt hh] at hmod
      rw [← hmod,mul_assoc] at hm
      exact ⟨e 0,h₀,Nat.eq_of_mul_eq_mul_left hD hm⟩

/-- Uniqueness of the digits of a multiple k*S with no carries. -/
theorem constant_expansion (he : ∀ i < s, e i < p) (hk : k < p)
    (ha : value p s e = k * repunit p s) : ∀ i < s, e i = k := by
  induction s generalizing e with
  | zero => intro i hi; omega
  | succ s ih =>
    have h₀ := low_digit (D := 1) (by rw [one_mul,ha] :
      1 * value p (s+1) e = k * repunit p (s+1))
    rw [one_mul, Nat.mod_eq_of_lt (he 0 (by omega)), Nat.mod_eq_of_lt hk] at h₀
    rw [value_succ, repunit_succ, h₀, mul_add, mul_one, mul_left_comm k p] at ha
    have ht := Nat.eq_of_mul_eq_mul_left (show 0 < p by omega) (Nat.add_left_cancel ha)
    intro i hi
    cases i with
    | zero => exact h₀
    | succ i =>
      exact ih (e := fun l => e (l+1)) (fun l hl => he (l+1) (by omega)) ht i (by omega)

theorem bounded_constant (he : ∀ i < s, e i ≤ j) (hD : 0 < D) (hp : D*j < p)
    (hdiv : repunit p s ∣ D * value p s e) :
    ∃ k ≤ j, value p s e = k * repunit p s ∧ ∀ i < s, e i = k := by
  obtain ⟨k,hk,ha⟩ := bounded_digits he hD hp.le hdiv
  have hj : j < p := lt_of_le_of_lt (Nat.le_mul_of_pos_left j hD) hp
  exact ⟨k,hk,ha,constant_expansion (fun i hi => (he i hi).trans_lt hj) (hk.trans_lt hj) ha⟩

/-- A character with the indicated bounded digits is a bounded power
of z^S when its D-th power is fixed under p-th powering. -/
theorem bounded_character {G : Type*} [GroupWithZero G] {z : G}
    (hp : 1 < p) (hz : z ≠ 0) (hord : orderOf z = p^s-1)
    (he : ∀ i < s, e i ≤ j) (hD : 0 < D) (hsmall : D*j ≤ p)
    (hf : ((z ^ value p s e)^D)^p = (z ^ value p s e)^D) :
    ∃ k ≤ j, z ^ value p s e = (z ^ repunit p s)^k := by
  rw [← pow_mul' z D (value p s e), character_fixed_iff hp hz hord] at hf
  obtain ⟨k,hk,ha⟩ := bounded_digits he hD hsmall hf
  exact ⟨k,hk,by rw [ha,pow_mul']⟩

end BoundedDigits
end RadicalDigits
