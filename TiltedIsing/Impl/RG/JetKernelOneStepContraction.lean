-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeContraction
import Mathlib.Tactic

/-!
# Field-selected contractions of kernels with abstract labels

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Labels can include jets: the covariance is evaluated
on the complete labels and actual positions. Occurrences, rather than
physical sites, determine the fermionic ordering and signs.

The unnormalized operator below is one fixed field-selection datum.
The branching factor `1/s!` belongs outside this operator. Absolute
convergence and weighted bounds are separate obligations.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Complete labelled position of an occurrence, with all contracted
occurrences preceding the external occurrences in the Wick ordering. -/
@[expose] def jetKernelOneStepOccurrences {L X : Type*} {q n : ℕ}
    (z : Fin (q + q) → L × X) (α : Fin n → L) (x : Fin n → X) :
    Fin (q + q + n) → L × X :=
  Fin.append z (fun i => (α i, x i))

/-- The actual jet covariance matrix on the selected black and white
occurrences. No deletion or jet expansion has yet been performed. -/
@[expose] def jetKernelOneStepCovariance {L X : Type*} {q : ℕ}
    (g : (L × X) → (L × X) → ℂ) (z : Fin (q + q) → L × X) :
    Matrix (Fin q) (Fin q) ℂ :=
  fun i j => g (z (Fin.castAdd q i)) (z (Fin.natAdd q j))

/-- Product of the complete input kernels in their original word order. -/
@[expose] noncomputable def jetKernelOneStepInputProduct
    {L X : Type*} {s N : ℕ} (a : GaussianOccurrenceFamily (Fin s) N)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ) (y : Fin N → L × X) : ℂ :=
  ∏ i, K i (fun j => (y ((a.words i).get j)).1)
    (fun j => (y ((a.words i).get j)).2)

/-- A field-selected, unnormalized contraction on abstract labelled
kernels. The sum is over internal labels as well as internal positions.
Colour and flavour constraints can be enforced by zero covariance entries.
-/
@[expose] noncomputable def jetKernelOneStepContraction
    {L X : Type*} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ) (α : Fin n → L) (x : Fin n → X) : ℂ :=
  ∑' z : Fin (q + q) → L × X,
    jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences z α x) *
      renormalizedVertexCumulant a (jetKernelOneStepCovariance g z)

/-- Exact signed BBF representation of the kernel contraction, with
jets carried as abstract labels.

`a` is the field-selection datum and original word order;
`heven` states that complete inputs are even; `g` is the full labelled
pairing, including both jet orders; `K` is the input kernel family;
`α`, `x` are the retained labels and positions. The conclusion replaces
the actual Berezin cumulant by its signed, interpolated tree formula.
The identity exchanges no infinite sums or integrals.
-/
theorem jetKernelOneStepContraction_eq_forest
    {L X : Type*} {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ) (α : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepContraction a g K α x =
      ∑' z : Fin (q + q) → L × X,
        jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences z α x) *
          gaussianMarkedTreeCoefficient a id id (renormalizedExternalVectors n)
            (jetKernelOneStepCovariance g z) (renormalizedExternalMonomial n) := by
  unfold jetKernelOneStepContraction
  apply tsum_congr
  intro z
  rw [renormalizedVertexCumulant_eq_forest a heven]

/-- Independent scalars on the inputs factor out with precisely their
product. This identity does not require convergence assumptions.

`c` supplies one scalar per complete input; every other
parameter is unchanged from the preceding statement. The conclusion records
the multihomogeneity of the field-selected contraction.
-/
theorem jetKernelOneStepContraction_smul_inputs
    {L X : Type*} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (c : Fin s → ℂ) (α : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepContraction a g (fun i α x => c i * K i α x) α x =
      (∏ i, c i) * jetKernelOneStepContraction a g K α x := by
  simp only [jetKernelOneStepContraction, jetKernelOneStepInputProduct,
    Finset.prod_mul_distrib, mul_assoc]
  exact tsum_mul_left

/-- A kernel is on site when it vanishes on every nonconstant position
tuple. This also applies to scalar and quadratic sectors. -/
@[expose] def JetKernelOneStepOnSite {L X : Type*} {n : ℕ}
    (K : (Fin n → L) → (Fin n → X) → ℂ) : Prop :=
  ∀ α x, (∃ i j, x i ≠ x j) → K α x = 0

/-- Self-contraction preserves spatial locality before any absolute
values or norms are taken.

`a` is a single-input field selection; `hK` says that
the complete input kernel is supported on site. The conclusion is
on-site support for the actual contracted kernel. This is the spatial
part; it makes no claim about output flavour or jet
sectors, which require the local endpoint's label classification.
-/
theorem jetKernelOneStepContraction_onSite
    {L X : Type*} {q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin 1) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin 1) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (hK : JetKernelOneStepOnSite (K 0)) :
    JetKernelOneStepOnSite (jetKernelOneStepContraction a g K) := by
  intro α x hx
  obtain ⟨r, t, hrt⟩ := hx
  have hmem (j : Fin (q + q + n)) : j ∈ a.words 0 := by
    obtain ⟨k, hk⟩ := a.exists_word_slot j
    have hj := List.get_mem (a.words (a.owner j)) k
    rw [hk] at hj
    simpa only [show a.owner j = 0 from Subsingleton.elim _ _] using hj
  obtain ⟨kr, hkr⟩ := List.mem_iff_get.mp (hmem (Fin.natAdd (q + q) r))
  obtain ⟨kt, hkt⟩ := List.mem_iff_get.mp (hmem (Fin.natAdd (q + q) t))
  unfold jetKernelOneStepContraction
  trans ∑' _z : Fin (q + q) → L × X, (0 : ℂ)
  swap
  · simp
  apply tsum_congr
  intro z
  have hzero := hK
    (fun j => ((jetKernelOneStepOccurrences z α x) ((a.words 0).get j)).1)
    (fun j => ((jetKernelOneStepOccurrences z α x) ((a.words 0).get j)).2)
    ⟨kr, kt, by
      change (jetKernelOneStepOccurrences z α x ((a.words 0).get kr)).2 ≠
        (jetKernelOneStepOccurrences z α x ((a.words 0).get kt)).2
      rw [hkr, hkt]
      simpa only [jetKernelOneStepOccurrences, Fin.append_right] using hrt⟩
  simp only [jetKernelOneStepInputProduct, Fin.prod_univ_one, hzero, zero_mul]

/-- A contraction cannot create a new external label. In particular,
contracting zero-jet quartic kernels retains only zero-jet labels.

`P` is any allowed-label predicate; `hK` is its support
property for every complete input. `hr` says that one retained label
fails this property. The conclusion is exact vanishing of the selected
contraction, before taking norms.
-/
theorem jetKernelOneStepContraction_label_support
    {L X : Type*} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ) (P : L → Prop)
    (hK : ∀ i α x, (∃ j, ¬P (α j)) → K i α x = 0)
    (α : Fin n → L) (x : Fin n → X) (r : Fin n) (hr : ¬P (α r)) :
    jetKernelOneStepContraction a g K α x = 0 := by
  unfold jetKernelOneStepContraction
  trans ∑' _z : Fin (q + q) → L × X, (0 : ℂ)
  swap
  · simp
  apply tsum_congr
  intro z
  let j := Fin.natAdd (q + q) r
  have hzero := hK (a.owner j)
    (fun k => ((jetKernelOneStepOccurrences z α x) ((a.words (a.owner j)).get k)).1)
    (fun k => ((jetKernelOneStepOccurrences z α x) ((a.words (a.owner j)).get k)).2)
    ⟨a.wordSlot j, by
      rw [a.get_wordSlot]
      simpa only [j, jetKernelOneStepOccurrences, Fin.append_right] using hr⟩
  have hprod : jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences z α x) = 0 := by
    exact Finset.prod_eq_zero (Finset.mem_univ (a.owner j)) hzero
  rw [hprod, zero_mul]

end TiltedIsing.Impl.RG
