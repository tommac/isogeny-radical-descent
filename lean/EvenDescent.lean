module
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Index
/-! Group-theoretic steps for radical towers. The inputs below are abstract
group elements, representations, and quotients. Arithmetic identifications
of these objects are outside this module. -/
@[expose] public section
namespace EvenDescent

section Matching
variable {G : Type*} [Group G] {x y : G} {t a e N : ℕ}

/-- An error term b in the ratio may be cleared if it commutes with y.
There is no ambient commutativity assumption. -/
theorem clear_error (B : Subgroup G) (hb : x * y⁻¹ ∈ B)
    (hc : ∀ b ∈ B, Commute y b) (he : ∀ b ∈ B, b^e = 1) :
    x^e = y^e := by
  have h := (hc _ hb).symm.mul_pow e
  rwa [inv_mul_cancel_right, he _ hb, one_mul] at h

/-- Allow different centralizer and exponent bounds. -/
theorem power_match (B : Subgroup G) (hb : x^(t*a) * (y^(t*a))⁻¹ ∈ B)
    (hc : ∀ b ∈ B, Commute (y^(t*a)) b) (he : ∀ b ∈ B, b^e = 1) :
    x^(t*a*e) = y^(t*a*e) := by
  rw [pow_mul x (t*a), pow_mul y (t*a)]
  exact clear_error B hb hc he

theorem square_power_match (B : Subgroup G) (hb : x^(t*a) * (y^(t*a))⁻¹ ∈ B)
    (hc : ∀ b ∈ B, Commute (y^(t*a)) b) (he : ∀ b ∈ B, b^a = 1) :
    x^(t*a^2) = y^(t*a^2) := by
  rw [sq, ← mul_assoc]
  exact power_match B hb hc he

/-- A uniform factorial exponent for any subgroup of order at most N. -/
theorem factorial_exponent (B : Subgroup G) [Finite B] (hB : Nat.card B ≤ N)
    (b : G) (hb : b ∈ B) : b^N.factorial = 1 := by
  have h : (⟨b,hb⟩ : B)^N.factorial = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr pow_card_eq_one').trans
      (Nat.dvd_factorial Nat.card_pos hB))
  exact congrArg (fun u : B => (u : G)) h

/-- Conjugation permutes the elements of a finite normal subgroup. -/
theorem factorial_centralizer (B : Subgroup G) [B.Normal] [Finite B]
    (hB : Nat.card B ≤ N) (y b : G) (hb : b ∈ B) :
    Commute (y^N.factorial) b := by
  let π : G →* Equiv.Perm B := (MulAut.toPerm B).comp MulAut.conjNormal
  have hd : Nat.card (Equiv.Perm B) ∣ N.factorial := by
    rw [Nat.card_perm]
    exact Nat.factorial_dvd_factorial hB
  have hh : π (y^N.factorial) = 1 := by
    rw [map_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_iff_pow_eq_one.mpr pow_card_eq_one').trans hd)
  have hf := congrArg (fun u : Equiv.Perm B => (u ⟨b,hb⟩ : G)) hh
  change (↑(MulAut.conjNormal (H := B) (y^N.factorial) ⟨b,hb⟩) : G) = b at hf
  rw [MulAut.conjNormal_apply, mul_inv_eq_iff_eq_mul] at hf
  exact hf

/-- Derive matching at the first common power from the relation modulo
B. Only the images of the two elements need commute. -/
theorem ratio_to_powers (B : Subgroup G) [B.Normal]
    (hcomm : Commute (QuotientGroup.mk' B x) (QuotientGroup.mk' B y))
    (h : (x*y⁻¹)^t ∈ B) (a : ℕ) : x^(t*a) * (y^(t*a))⁻¹ ∈ B := by
  let π := QuotientGroup.mk' B
  change Commute (π x) (π y) at hcomm
  have he : π ((x*y⁻¹)^t) = 1 := (QuotientGroup.eq_one_iff _).mpr h
  rw [map_pow, map_mul, map_inv, hcomm.inv_right.mul_pow, inv_pow, mul_inv_eq_one] at he
  apply (QuotientGroup.eq_one_iff _).mp
  change π (x^(t*a) * (y^(t*a))⁻¹) = 1
  rw [map_mul, map_inv, map_pow, map_pow, pow_mul, pow_mul, he, mul_inv_cancel]

/-- Frobenius and inertia powers match using only a cardinality bound,
commutativity in the quotient, and a relation on their ratio. -/
theorem factorial_match (B : Subgroup G) [B.Normal] [Finite B]
    (hB : Nat.card B ≤ N)
    (hcomm : Commute (QuotientGroup.mk' B x) (QuotientGroup.mk' B y))
    (h : (x*y⁻¹)^t ∈ B) :
    x^(t*N.factorial^2) = y^(t*N.factorial^2) := by
  refine square_power_match B (ratio_to_powers B hcomm h _) ?_ (factorial_exponent B hB)
  intro b hb
  rw [pow_mul]
  exact factorial_centralizer B hB _ _ hb

end Matching

section Conjugation
variable {G : Type*} [Group G] {s h : G} {q p r n : ℕ}

/-- Iterated conjugation acts by iterated integer powering. -/
theorem iterate_conj (hc : s*h*s⁻¹ = h^q) (k : ℕ) :
    s^k * h * (s^k)⁻¹ = h^(q^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_inv_rev, mul_assoc s (s^k) h, ← mul_assoc,
      mul_assoc s (s^k*h), ih, ← conj_pow, hc, ← pow_mul, ← pow_succ']

theorem conjugator_period (hc : s*h*s⁻¹ = h^q) {k : ℕ} (hs : s^k = 1) :
    q^k ≡ 1 [MOD orderOf h] := by
  apply pow_eq_pow_iff_modEq.mp
  rw [← iterate_conj hc, hs]
  simp

theorem fermat_iterate (hp : p.Prime) (q r : ℕ) :
    q^(p^r) ≡ q [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow]
  exact ZMod.pow_card_pow _

/-- A p-power conjugator acting by a nontrivial scalar modulo p
forces the order of the conjugated element to be prime to p. -/
theorem no_p_divisor (hp : p.Prime) (hs : s^(p^r) = 1)
    (hc : s*h*s⁻¹ = h^q) (hq : ¬q ≡ 1 [MOD p]) : ¬ p ∣ orderOf h := by
  intro hd
  exact hq ((fermat_iterate hp q r).symm.trans ((conjugator_period hc hs).of_dvd hd))

theorem p_power_trivial (hp : p.Prime) (hs : s^(p^r) = 1) (hh : h^(p^n) = 1)
    (hc : s*h*s⁻¹ = h^q) (hq : ¬q ≡ 1 [MOD p]) : h = 1 := by
  have hcop := hp.coprime_iff_not_dvd.mpr (no_p_divisor hp hs hc hq)
  exact orderOf_eq_one_iff.mp ((hcop.symm.pow_right n).eq_one_of_dvd
    (orderOf_dvd_iff_pow_eq_one.mpr hh))

theorem p_group_trivial (hp : p.Prime) (hG : IsPGroup p G)
    (hc : s*h*s⁻¹ = h^q) (hq : ¬q ≡ 1 [MOD p]) : h = 1 := by
  obtain ⟨r,hs⟩ := hG s
  obtain ⟨n,hh⟩ := hG h
  exact p_power_trivial hp hs hh hc hq

end Conjugation

section ShortMatch
variable {G : Type*} [Group G] {x y : G} {i j t N : ℕ}

/-- Repetition of two ratios cancels at the *difference* of the times,
without commuting x with y. -/
theorem collision (hij : i ≤ j)
    (he : x^i * (y^i)⁻¹ = x^j * (y^j)⁻¹) : x^(j-i) = y^(j-i) := by
  have h := congrArg (fun z => z * y^j) he
  change x^i * (y^i)⁻¹ * y^j = x^j * (y^j)⁻¹ * y^j at h
  rw [inv_mul_cancel_right, show y^j = y^i * y^(j-i) by rw [← pow_add, Nat.add_sub_of_le hij],
    show x^j = x^i * x^(j-i) by rw [← pow_add, Nat.add_sub_of_le hij],
    mul_assoc, inv_mul_cancel_left] at h
  exact (mul_left_cancel h).symm

/-- Pigeonhole form. The ratio sequence need only lie in a finite set
for its first N+1 terms. No subgroup hypothesis is required. -/
theorem short_match (S : Set G) [Finite S] (hS : Nat.card S ≤ N)
    (h : ∀ i ≤ N, x^i * (y^i)⁻¹ ∈ S) :
    ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ x^k = y^k := by
  let := Fintype.ofFinite S
  let f : Fin (N+1) → S := fun i => ⟨_,h i.val (by omega)⟩
  have hlt : Fintype.card S < Fintype.card (Fin (N+1)) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    omega
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hr : x^i.val * (y^i.val)⁻¹ = x^j.val * (y^j.val)⁻¹ := congrArg Subtype.val he
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun hh => hne (Fin.ext hh)) with hlt'|hlt'
  · exact ⟨j.val-i.val,by omega,by omega,collision hlt'.le hr⟩
  · exact ⟨i.val-j.val,by omega,by omega,collision hlt'.le hr.symm⟩

/-- The pair-dependent multiplier is bounded by the subgroup order.
No centralizer or exponent assumptions are used. -/
theorem short_match_quotient (B : Subgroup G) [B.Normal] [Finite B] (hB : Nat.card B ≤ N)
    (hcomm : Commute (QuotientGroup.mk' B x) (QuotientGroup.mk' B y))
    (h : (x*y⁻¹)^t ∈ B) : ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ x^(t*k) = y^(t*k) := by
  have hr (i : ℕ) (_ : i ≤ N) : (x^t)^i * ((y^t)^i)⁻¹ ∈ (B : Set G) := by
    rw [← pow_mul, ← pow_mul]
    exact ratio_to_powers B hcomm h i
  obtain ⟨k,hk,hN,he⟩ := short_match (B : Set G) hB hr
  exact ⟨k,hk,hN,by rw [pow_mul, pow_mul, he]⟩

/-- One N! suffices uniformly, improving the two-stage (N!)² estimate. -/
theorem single_factorial_match (B : Subgroup G) [B.Normal] [Finite B]
    (hB : Nat.card B ≤ N)
    (hcomm : Commute (QuotientGroup.mk' B x) (QuotientGroup.mk' B y))
    (h : (x*y⁻¹)^t ∈ B) : x^(t*N.factorial) = y^(t*N.factorial) := by
  obtain ⟨k,hk,hN,he⟩ := short_match_quotient B hB hcomm h
  obtain ⟨d,hd⟩ := Nat.dvd_factorial hk hN
  rw [hd, ← mul_assoc, pow_mul x (t*k), pow_mul y (t*k), he]

end ShortMatch

section Separation
variable {G : Type*} [Group G] {p : ℕ}

/-- A family of p-group images separating points suffices. The integer
lift of the character is allowed to vary with the image. -/
theorem separated_p_images (hp : p.Prime) {ι : Type*} {P : ι → Type*} [∀ i, Group (P i)]
    (π : ∀ i, G →* P i) (hpG : ∀ i, IsPGroup p (P i))
    (hsep : ∀ g, (∀ i, π i g = 1) → g = 1) (s h : G)
    (ha : ∀ i, ∃ q : ℕ, ¬q ≡ 1 [MOD p] ∧ π i (s*h*s⁻¹) = (π i h)^q) : h = 1 := by
  apply hsep
  intro i
  obtain ⟨q,hq,hc⟩ := ha i
  rw [map_mul, map_mul, map_inv] at hc
  exact p_group_trivial hp (hpG i) hc hq

end Separation

section FixedPoints
variable {G K V : Type*} [Group G] [Group K] [MulAction G V]

/-- Only the already fixed points must be fixed by the quotient kernel.
The entire ambient action need not factor through that quotient. -/
theorem fixed_pullback (H : Subgroup G) (π : G →* K)
    (hker : ∀ v ∈ MulAction.fixedPoints H V, ∀ g ∈ π.ker, g • v = v) :
    MulAction.fixedPoints ((H.map π).comap π) V = MulAction.fixedPoints H V := by
  ext v
  constructor
  · intro h
    exact MulAction.mem_fixedPoints.mpr fun x =>
      MulAction.mem_fixedPoints.mp h ⟨x.val,Subgroup.le_comap_map π H x.property⟩
  · intro h
    refine MulAction.mem_fixedPoints.mpr fun g => ?_
    obtain ⟨x,hx,he⟩ := Subgroup.mem_map.mp (Subgroup.mem_comap.mp g.property)
    have hk : x⁻¹*g.val ∈ π.ker := by simp [MonoidHom.mem_ker, he]
    have h₁ := hker v h _ hk
    have h₂ : x • v = v := MulAction.mem_fixedPoints.mp h ⟨x,hx⟩
    rw [Subgroup.smul_def, ← mul_inv_cancel_left x g.val, mul_smul, h₁, h₂]

theorem finite_descent [Finite K] (H : Subgroup G) (π : G →* K)
    (hker : ∀ v ∈ MulAction.fixedPoints H V, ∀ g ∈ π.ker, g • v = v) :
    ∃ U : Subgroup G, H ≤ U ∧ U.FiniteIndex ∧
      MulAction.fixedPoints U V = MulAction.fixedPoints H V :=
  ⟨(H.map π).comap π, Subgroup.le_comap_map π H, inferInstance, fixed_pullback H π hker⟩

end FixedPoints

section LiftCentral
variable {G : Type*} [Group G] {p r N : ℕ} {x y g : G}

/-- A pair with identical images has a common positive power of index
at most the size of the kernel. -/
theorem same_image (B : Subgroup G) [B.Normal] [Finite B] (hB : Nat.card B ≤ N)
    (he : QuotientGroup.mk' B x = QuotientGroup.mk' B y) :
    ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ x^k = y^k := by
  have hc : Commute (QuotientGroup.mk' B x) (QuotientGroup.mk' B y) := by
    rw [he]
  have hb : (x*y⁻¹)^1 ∈ B := by
    rw [pow_one, ← div_eq_mul_inv]
    exact QuotientGroup.eq_iff_div_mem.mp he
  simpa only [one_mul] using short_match_quotient B hB hc hb

/-- A p-element commuting with g modulo a normal subgroup of order
less than p already commutes with g. No simplicity assumption. -/
theorem lift_commute (B : Subgroup G) [B.Normal] [Finite B] (hB : Nat.card B < p)
    (hp : p.Prime) (hy : y^(p^r) = 1)
    (hc : Commute (QuotientGroup.mk' B g) (QuotientGroup.mk' B y)) :
    Commute g y := by
  have he : QuotientGroup.mk' B (g*y*g⁻¹) = QuotientGroup.mk' B y := by
    rw [map_mul, map_mul, map_inv, hc.mul_inv_cancel]
  obtain ⟨k,hk,hN,heq⟩ := same_image B le_rfl he
  rw [conj_pow] at heq
  have hc' : Commute g (y^k) := mul_inv_eq_iff_eq_mul.mp heq
  have hcop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (hN.trans_lt hB))
  have hco : k.Coprime (orderOf y) :=
    (hcop.symm.pow_right r).of_dvd_right (orderOf_dvd_iff_pow_eq_one.mpr hy)
  obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime hco
  exact hm ▸ hc'.pow_right m

theorem central_p_element (B : Subgroup G) [B.Normal] [Finite B] (hB : Nat.card B < p)
    (hp : p.Prime) (hy : y^(p^r) = 1)
    (hc : ∀ g, Commute (QuotientGroup.mk' B g) (QuotientGroup.mk' B y)) :
    y ∈ Subgroup.center G :=
  Subgroup.mem_center_iff.mpr fun g => lift_commute B hB hp hy (hc g)

end LiftCentral
end EvenDescent
