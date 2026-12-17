module
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Module.End
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.NumberTheory.Padics.RingHoms
/-!
Stability on arbitrary diagonal powers via the linear span of an image.
The statements are algebraic. The identification of Galois images,
a bicommutant theorem, and the arithmetic of torsion are separate inputs.
-/
@[expose] public section
namespace IsogenyDescent

variable {G R V : Type*} [Group G] [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- The linear span of the image in the endomorphism module. -/
def imageSpan (ρ : G →* Module.End R V) (N : Subgroup G) : Submodule R (Module.End R V) :=
  Submodule.span R (ρ '' (N : Set G))

/-- Stability means inclusion of the image for each element.
Equality follows using the inverse in the subgroup. -/
def Stable (ρ : G →* Module.End R V) (N : Subgroup G) (W : Submodule R V) : Prop :=
  ∀ g ∈ N, ∀ v ∈ W, ρ g v ∈ W

variable {ρ : G →* Module.End R V} {N H D : Subgroup G} {W : Submodule R V}

theorem mem_span {g : G} (hg : g ∈ N) : ρ g ∈ imageSpan ρ N :=
  Submodule.subset_span ⟨g,hg,rfl⟩

theorem span_mono (h : N ≤ H) : imageSpan ρ N ≤ imageSpan ρ H :=
  Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr h))

theorem span_le_iff :
    imageSpan ρ H ≤ imageSpan ρ N ↔ ∀ g ∈ H, ρ g ∈ imageSpan ρ N := by
  constructor
  · exact fun h g hg => h (mem_span hg)
  · intro h
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    exact h g hg

theorem span_eq (h : N ≤ H) (hi : ∀ g ∈ H, ρ g ∈ imageSpan ρ N) :
    imageSpan ρ H = imageSpan ρ N :=
  le_antisymm (span_le_iff.mpr hi) (span_mono h)

/-- An N-stable submodule is preserved by every linear combination
of the operators arising from N. -/
theorem Stable.span_apply (hs : Stable ρ N W) {T : Module.End R V} (ht : T ∈ imageSpan ρ N)
    {v : V} (hv : v ∈ W) : T v ∈ W := by
  induction ht using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g,hg,rfl⟩ := hf
    exact hs g hg v hv
  | zero => exact W.zero_mem
  | add _ _ _ _ ih jh => exact W.add_mem ih jh
  | smul a _ _ ih => exact W.smul_mem a ih

theorem Stable.transfer (hs : Stable ρ N W) (hi : ∀ g ∈ H, ρ g ∈ imageSpan ρ N) :
    Stable ρ H W := fun g hg _ hv => hs.span_apply (hi g hg) hv

theorem stable_iff (h : N ≤ H) (hi : ∀ g ∈ H, ρ g ∈ imageSpan ρ N) :
    Stable ρ N W ↔ Stable ρ H W :=
  ⟨fun hs => hs.transfer hi, fun hs g hg => hs g (h hg)⟩

/-- The image span is preserved by left multiplication from the subgroup. -/
theorem group_mul_span {g : G} (hg : g ∈ N) {T : Module.End R V}
    (ht : T ∈ imageSpan ρ N) : ρ g * T ∈ imageSpan ρ N := by
  induction ht using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,hk,rfl⟩ := hf
    rw [← map_mul]
    exact mem_span (N.mul_mem hg hk)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ih jh => rw [mul_add]; exact Submodule.add_mem _ ih jh
  | smul a _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ a ih

theorem span_mul {S T : Module.End R V} (hs : S ∈ imageSpan ρ N)
    (ht : T ∈ imageSpan ρ N) : S * T ∈ imageSpan ρ N := by
  induction hs using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g,hg,rfl⟩ := hf
    exact group_mul_span hg ht
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ih jh => rw [add_mul]; exact Submodule.add_mem _ ih jh
  | smul a _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a ih

/-- Requiring both the operator and its inverse to lie in the span
makes this a subgroup without assumptions on the coefficient ring. -/
def spanGroup (ρ : G →* Module.End R V) (N : Subgroup G) : Subgroup G where
  carrier := {g | ρ g ∈ imageSpan ρ N ∧ ρ (g⁻¹) ∈ imageSpan ρ N}
  one_mem' := ⟨mem_span N.one_mem,mem_span (N.inv_mem N.one_mem)⟩
  mul_mem' := by
    intro g h hg hh
    constructor
    · rw [map_mul]
      exact span_mul hg.1 hh.1
    · rw [mul_inv_rev, map_mul]
      exact span_mul hh.2 hg.2
  inv_mem' := by
    intro g hg
    exact ⟨hg.2,by rw [inv_inv]; exact hg.1⟩

theorem le_spanGroup_iff :
    H ≤ spanGroup ρ N ↔ ∀ g ∈ H, ρ g ∈ imageSpan ρ N :=
  ⟨fun h _ hg => (h hg).1,fun h g hg => ⟨h g hg,h _ (H.inv_mem hg)⟩⟩

/-- Adjoining H to any overgroup D of N preserves the whole image span. -/
theorem span_join (hD : N ≤ D) (hi : ∀ g ∈ H, ρ g ∈ imageSpan ρ N) :
    imageSpan ρ (H ⊔ D) = imageSpan ρ D := by
  apply span_eq le_sup_right
  apply le_spanGroup_iff.mp
  exact sup_le (le_spanGroup_iff.mpr (fun g hg => span_mono hD (hi g hg)))
    (le_spanGroup_iff.mpr (fun _ hg => mem_span hg))

theorem Stable.join (hs : Stable ρ D W) (hD : N ≤ D)
    (hi : ∀ g ∈ H, ρ g ∈ imageSpan ρ N) : Stable ρ (H ⊔ D) W :=
  hs.transfer (span_le_iff.mp (span_join hD hi).le)


section Powers

/-- Coordinatewise extension of a linear operator to an arbitrary power. -/
def diagOp (ι : Type*) : Module.End R V →ₗ[R] Module.End R (ι → V) where
  toFun T := T.compLeft ι
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The same group element acts on every coordinate. -/
def diagonal (ρ : G →* Module.End R V) (ι : Type*) : G →* Module.End R (ι → V) where
  toFun g := diagOp ι (ρ g)
  map_one' := by rw [map_one]; rfl
  map_mul' x y := by rw [map_mul]; rfl

variable {ι : Type*}

theorem diagonal_apply (g : G) (v : ι → V) (i : ι) :
    diagonal ρ ι g v i = ρ g (v i) := rfl

theorem diagonal_span (ι : Type*) :
    imageSpan (diagonal ρ ι) N = (imageSpan ρ N).map (diagOp ι) := by
  unfold imageSpan
  rw [Submodule.map_span, Set.image_image]
  rfl

theorem diagonal_transfer {U : Submodule R (ι → V)} (hs : Stable (diagonal ρ ι) N U)
    (hi : ∀ g ∈ H, ρ g ∈ imageSpan ρ N) : Stable (diagonal ρ ι) H U := by
  apply hs.transfer
  intro g hg
  rw [diagonal_span]
  exact Submodule.mem_map.mpr ⟨ρ g,hi g hg,rfl⟩

theorem diagonal_stable_iff {U : Submodule R (ι → V)} (h : N ≤ H)
    (hi : ∀ g ∈ H, ρ g ∈ imageSpan ρ N) :
    Stable (diagonal ρ ι) N U ↔ Stable (diagonal ρ ι) H U :=
  ⟨fun hs => diagonal_transfer hs hi, fun hs g hg => hs g (h hg)⟩

/-- Equality for the join holds on arbitrary diagonal powers, even
when the subgroup D is not contained in H. -/
theorem diagonal_join_iff {U : Submodule R (ι → V)} (hD : N ≤ D)
    (hi : ∀ g ∈ H, ρ g ∈ imageSpan ρ N) :
    Stable (diagonal ρ ι) D U ↔ Stable (diagonal ρ ι) (H ⊔ D) U :=
  diagonal_stable_iff le_sup_right (span_le_iff.mp (span_join hD hi).le)

/-- Evaluation of the entire operator at a prescribed tuple. -/
def evaluate (v : ι → V) : Module.End R V →ₗ[R] (ι → V) where
  toFun T i := T (v i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evaluation_injective {v : ι → V} (hv : Submodule.span R (Set.range v) = ⊤) :
    Function.Injective (evaluate (R := R) v) := by
  intro S T he
  apply LinearMap.ext_on hv
  rintro _ ⟨i,rfl⟩
  exact congrFun he i

/-- The test module records the effect of all operators in the image
span on a single tuple. It is N-stable by left multiplication. -/
def testModule (ρ : G →* Module.End R V) (N : Subgroup G) (v : ι → V) :
    Submodule R (ι → V) := (imageSpan ρ N).map (evaluate v)

theorem tuple_mem (v : ι → V) : v ∈ testModule ρ N v := by
  exact Submodule.mem_map.mpr ⟨ρ 1,mem_span N.one_mem,by rw [map_one]; rfl⟩

theorem test_stable (v : ι → V) : Stable (diagonal ρ ι) N (testModule ρ N v) := by
  intro g hg u hu
  obtain ⟨T,ht,rfl⟩ := Submodule.mem_map.mp hu
  exact Submodule.mem_map.mpr ⟨ρ g * T,group_mul_span hg ht,rfl⟩

/-- Converse with a single test submodule. The tuple may be any
spanning family, including a finite generating list when one exists. -/
theorem span_iff_single_test {v : ι → V} (hv : Submodule.span R (Set.range v) = ⊤) :
    (∀ g ∈ H, ρ g ∈ imageSpan ρ N) ↔
      Stable (diagonal ρ ι) H (testModule ρ N v) := by
  refine ⟨fun hi => diagonal_transfer (test_stable v) hi, ?_⟩
  intro hs g hg
  obtain ⟨T,ht,he⟩ := Submodule.mem_map.mp (hs g hg v (tuple_mem v))
  have heq : T = ρ g := evaluation_injective hv he
  exact heq ▸ ht

theorem span_iff_stability_transfer {v : ι → V} (hv : Submodule.span R (Set.range v) = ⊤) :
    (∀ g ∈ H, ρ g ∈ imageSpan ρ N) ↔
      ∀ U : Submodule R (ι → V), Stable (diagonal ρ ι) N U → Stable (diagonal ρ ι) H U :=
  ⟨fun hi _ hs => diagonal_transfer hs hi,
   fun h => (span_iff_single_test hv).mpr (h _ (test_stable v))⟩

/-- A test independent of the choice of a generating set. -/
theorem span_iff_full_power :
    (∀ g ∈ H, ρ g ∈ imageSpan ρ N) ↔
      ∀ U : Submodule R (V → V), Stable (diagonal ρ V) N U → Stable (diagonal ρ V) H U :=
  span_iff_stability_transfer (v := id) (by simp)

end Powers

section Centralizer
variable {T : Type*} [AddCommGroup T] [Module R T]
  {σ : G →* Module.End R T} {O : Set (Module.End R T)} {a : R}

/-- The prescribed endomorphisms may be any set, for example the
integral endomorphisms of an abelian variety acting on a Tate module. -/
def Centralizes (O : Set (Module.End R T)) (X : Module.End R T) : Prop :=
  ∀ Y ∈ O, Commute X Y

theorem centralizer_saturated (ha : Function.Injective (fun x : T => a • x))
    {Z : Module.End R T} (hz : Centralizes O (a • Z)) : Centralizes O Z := by
  intro Y hy
  apply LinearMap.ext
  intro x
  apply ha
  have he := LinearMap.congr_fun (hz Y hy).eq x
  simp only [Module.End.mul_apply, LinearMap.smul_apply, map_smul] at he
  exact he

/-- If two operators in the centralizer are congruent modulo a,
their divided difference still belongs to the centralizer. -/
theorem divided_difference (ha : Function.Injective (fun x : T => a • x))
    {X Y Z : Module.End R T} (hx : Centralizes O X) (hy : Centralizes O Y)
    (he : X = Y + a • Z) : Centralizes O Z := by
  apply centralizer_saturated ha
  intro B hb
  have h := (hx _ hb).eq
  rw [he, add_mul, mul_add, (hy _ hb).eq] at h
  exact add_left_cancel h

/-- Take a = ℓ^c in the exceptional-prime application. The inclusion
a C ⊆ imageSpan and the matching modulo a are explicit hypotheses. -/
theorem congruence_span (ha : Function.Injective (fun x : T => a • x))
    (hN : ∀ h ∈ N, Centralizes O (σ h))
    (hH : ∀ g ∈ H, Centralizes O (σ g))
    (hscale : ∀ Z, Centralizes O Z → a • Z ∈ imageSpan σ N)
    (hmatch : ∀ g ∈ H, ∃ h ∈ N, ∃ Z, σ g = σ h + a • Z) :
    ∀ g ∈ H, σ g ∈ imageSpan σ N := by
  intro g hg
  obtain ⟨h,hh,Z,he⟩ := hmatch g hg
  have hz := divided_difference ha (hH g hg) (hN h hh) he
  rw [he]
  exact Submodule.add_mem _ (mem_span hh) (hscale Z hz)

end Centralizer

section Quotients
variable {U : Type*} [AddCommMonoid U] [Module R U]
    {τ : G →* Module.End R U} {π : V →ₗ[R] U}

/-- A linear combination of operators on V descends to the same
linear combination on its equivariant image. -/
theorem descend_operator (he : ∀ g x, π (ρ g x) = τ g (π x))
    {A : Module.End R V} (hA : A ∈ imageSpan ρ N) :
    ∃ B ∈ imageSpan τ N, ∀ x, π (A x) = B (π x) := by
  induction hA using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g,hg,rfl⟩ := hf
    exact ⟨τ g,mem_span hg,he g⟩
  | zero => exact ⟨0,Submodule.zero_mem _,fun x => by simp⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨B,hb,heB⟩ := ih
    obtain ⟨C,hc,heC⟩ := jh
    exact ⟨B+C,Submodule.add_mem _ hb hc,fun x => by
      rw [LinearMap.add_apply,map_add,heB,heC,LinearMap.add_apply]⟩
  | smul a _ _ ih =>
    obtain ⟨B,hb,heB⟩ := ih
    exact ⟨a • B,Submodule.smul_mem _ a hb,fun x => by
      rw [LinearMap.smul_apply,map_smul,heB,LinearMap.smul_apply]⟩

theorem quotient_span (hp : Function.Surjective π)
    (he : ∀ g x, π (ρ g x) = τ g (π x))
    (hi : ∀ g ∈ H, ρ g ∈ imageSpan ρ N) :
    ∀ g ∈ H, τ g ∈ imageSpan τ N := by
  intro g hg
  obtain ⟨B,hb,heB⟩ := descend_operator he (hi g hg)
  have heq : τ g = B := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := hp y
    exact (he g x).symm.trans (heB x)
  rwa [heq]

theorem quotient_join_iff {ι : Type*} {W : Submodule R (ι → U)}
    (hp : Function.Surjective π) (he : ∀ g x, π (ρ g x) = τ g (π x))
    (hD : N ≤ D) (hi : ∀ g ∈ H, ρ g ∈ imageSpan ρ N) :
    Stable (diagonal τ ι) D W ↔ Stable (diagonal τ ι) (H ⊔ D) W :=
  diagonal_join_iff hD (quotient_span hp he hi)

end Quotients

section AdditiveKernels
variable {U ι : Type*} [AddCommGroup U] [Module R U]
    {τ : G →* Module.End R U} {π : V →ₗ[R] U}

/-- For a torsion level on which every scalar acts as an ordinary
integer, every additive subgroup of every diagonal power is linear. -/
def linearKernel (W : AddSubgroup (ι → U))
    (hint : ∀ r : R, ∃ n : ℕ, ∀ y : U, r • y = n • y) :
    Submodule R (ι → U) where
  carrier := W
  zero_mem' := W.zero_mem
  add_mem' := W.add_mem
  smul_mem' r x hx := by
    obtain ⟨n,hn⟩ := hint r
    have hs : r • x = n • x := funext fun i => hn (x i)
    rw [hs]
    exact W.nsmul_mem hx n

/-- For an arbitrary additive subgroup of an arbitrary diagonal power
of the quotient module, the same group H works for every D containing N. -/
theorem additive_kernel_iff (W : AddSubgroup (ι → U))
    (hint : ∀ r : R, ∃ n : ℕ, ∀ y : U, r • y = n • y)
    (hp : Function.Surjective π) (he : ∀ g x, π (ρ g x) = τ g (π x))
    (hD : N ≤ D) (hi : ∀ g ∈ H, ρ g ∈ imageSpan ρ N) :
    (∀ g ∈ D, ∀ x ∈ W, (fun i => τ g (x i)) ∈ W) ↔
      (∀ g ∈ H ⊔ D, ∀ x ∈ W, (fun i => τ g (x i)) ∈ W) :=
  quotient_join_iff (W := linearKernel W hint) hp he hD hi

end AdditiveKernels

section PadicKernels
variable {ℓ : ℕ} [Fact ℓ.Prime] {T U ι : Type*} [AddCommGroup T] [Module ℤ_[ℓ] T]
  [AddCommGroup U] [Module ℤ_[ℓ] U] {j c : ℕ}

/-- Approximate a p-adic scalar by an integer modulo the torsion level.
No finiteness or freeness assumption on U is needed. -/
theorem padic_scalar (hU : ∀ y : U, (ℓ^j : ℕ) • y = 0) (r : ℤ_[ℓ]) :
    ∃ n : ℕ, ∀ y : U, r • y = n • y := by
  refine ⟨r.appr j,fun y => ?_⟩
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec j r)
  rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], ← sub_eq_zero, ← sub_smul, hb,
    mul_comm, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hU, smul_zero]

/-- The complete algebraic implication on one primary torsion level.
The centralizer bound and the congruence lifting property are hypotheses. -/
theorem padic_kernel_iff {σ : G →* Module.End ℤ_[ℓ] T} {τ : G →* Module.End ℤ_[ℓ] U}
    {O : Set (Module.End ℤ_[ℓ] T)} {π : T →ₗ[ℤ_[ℓ]] U}
    (ha : Function.Injective (fun x : T => (ℓ : ℤ_[ℓ])^c • x))
    (hN : N ≤ H) (hH : ∀ g ∈ H, Centralizes O (σ g))
    (hscale : ∀ Z, Centralizes O Z → (ℓ : ℤ_[ℓ])^c • Z ∈ imageSpan σ N)
    (hmatch : ∀ g ∈ H, ∃ h ∈ N, ∃ Z, σ g = σ h + (ℓ : ℤ_[ℓ])^c • Z)
    (hU : ∀ y : U, (ℓ^j : ℕ) • y = 0)
    (hp : Function.Surjective π) (he : ∀ g x, π (σ g x) = τ g (π x))
    (hD : N ≤ D) (W : AddSubgroup (ι → U)) :
    (∀ g ∈ D, ∀ x ∈ W, (fun i => τ g (x i)) ∈ W) ↔
      (∀ g ∈ H ⊔ D, ∀ x ∈ W, (fun i => τ g (x i)) ∈ W) :=
  additive_kernel_iff W (padic_scalar hU) hp he hD
    (congruence_span ha (fun g hg => hH g (hN hg)) hH hscale hmatch)

end PadicKernels
end IsogenyDescent
