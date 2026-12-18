-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchGram
public import TiltedIsing.Impl.RG.FirstIntegrationFatExterior
import Mathlib.Tactic

/-! # Assemble balanced patch blocks and their exterior transformation

See the proof of Proposition 5.5 [`prop:fat_pattern`]; §5.3 [`sec:first-integration`]. Balance of the complement and its
pairing are derived from balance of the selected blocks. No determinant
gain or exceptional-row bound is assumed in the construction.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge Dimers Grassmann

/-- The unselected complement has equal black and white counts, because
the ambient support and each selected patch are balanced. -/
theorem selectedPatch_complement_card {n t : ℕ}
    (lb lw : Fin n → Option (Fin t))
    (hb : ∀ p : Fin t, Fintype.card {i // lb i = some p} =
      Fintype.card {j // lw j = some p}) :
    Fintype.card {i // lb i = none} = Fintype.card {j // lw j = none} := by
  classical
  have htotal (l : Fin n → Option (Fin t)) :
      n = Fintype.card {i // l i = none} +
        ∑ p : Fin t, Fintype.card {i // l i = some p} := by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv l)
    simpa [Fintype.card_sigma, Fintype.sum_option] using h.symm
  have he : (∑ p : Fin t, Fintype.card {i // lb i = some p}) =
      ∑ p : Fin t, Fintype.card {j // lw j = some p} :=
    Finset.sum_congr rfl (fun p _ => hb p)
  have hl := htotal lb
  have hw := htotal lw
  omega

/-- Reindex the white vertices block by block, including the complement.
This constructs the arbitrary complement pairing of the proof of Proposition 5.5 [`prop:fat_pattern`]. -/
@[expose] noncomputable def selectedPatchWhiteReindex {n t : ℕ}
    (lb lw : Fin n → Option (Fin t))
    (hb : ∀ p : Fin t, Fintype.card {i // lb i = some p} =
      Fintype.card {j // lw j = some p}) : Equiv.Perm (Fin n) := by
  classical
  apply Equiv.ofFiberEquiv (f := lb) (g := lw)
  intro p
  apply Fintype.equivOfCardEq
  cases p with
  | none => exact selectedPatch_complement_card lb lw hb
  | some p => exact hb p

theorem selectedPatchWhiteReindex_label {n t : ℕ}
    (lb lw : Fin n → Option (Fin t))
    (hb : ∀ p : Fin t, Fintype.card {i // lb i = some p} =
      Fintype.card {j // lw j = some p}) (i : Fin n) :
    lw (selectedPatchWhiteReindex lb lw hb i) = lb i := by
  classical
  unfold selectedPatchWhiteReindex
  exact Equiv.ofFiberEquiv_map _ i

/-- Construct the selected-patch support from independently enumerated
black and white supports and balanced patch labels. The white support
is only permuted, so no physical vertex is added or removed. -/
@[expose] noncomputable def SelectedPatchSupport.ofBalancedLabels {n t : ℕ}
    (b w : Fin n → HexCoord) (hbinj : Function.Injective b)
    (hwinj : Function.Injective w) (lb lw : Fin n → Option (Fin t))
    (hb : ∀ p : Fin t, Fintype.card {i // lb i = some p} =
      Fintype.card {j // lw j = some p}) : SelectedPatchSupport n t where
  black := b
  white := w ∘ selectedPatchWhiteReindex lb lw hb
  black_injective := hbinj
  white_injective := hwinj.comp (selectedPatchWhiteReindex lb lw hb).injective
  patch := lb

theorem selectedPatch_ofBalancedLabels_white_range {n t : ℕ}
    (b w : Fin n → HexCoord) (hbinj : Function.Injective b)
    (hwinj : Function.Injective w) (lb lw : Fin n → Option (Fin t))
    (hb : ∀ p : Fin t, Fintype.card {i // lb i = some p} =
      Fintype.card {j // lw j = some p}) :
    Set.range (SelectedPatchSupport.ofBalancedLabels b w hbinj hwinj lb lw hb).white =
      Set.range w := by
  exact (selectedPatchWhiteReindex lb lw hb).surjective.range_comp w

/-- The actual selected-patch matrix is block diagonal for its patch
labels. In particular there is no cross-patch Kasteleyn entry. -/
theorem selectedPatchMatrix_off_block {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights) (i j : Fin n)
    (hij : S.patch i ≠ S.patch j) : selectedPatchMatrix S w i j = 0 := by
  have hne : i ≠ j := fun he => hij (congrArg S.patch he)
  simp [selectedPatchMatrix, hne, Ne.symm hij]

/-- Exact determinant factorization over the selected patch blocks and
the complement, without a phase assumption. -/
theorem selectedPatchMatrix_det_blocks {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights) :
    (selectedPatchMatrix S w).det = ∏ p : Option (Fin t),
      ((selectedPatchMatrix S w).toSquareBlock S.patch p).det := by
  letI : LinearOrder (Option (Fin t)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  letI : LT (Option (Fin t)) := (inferInstance : Preorder (Option (Fin t))).toLT
  have htri : (selectedPatchMatrix S w).BlockTriangular S.patch := by
    intro i j hij
    exact selectedPatchMatrix_off_block S w i j (ne_of_gt hij)
  exact htri.det_fintype

/-- The complement block contributes exactly one to the determinant,
including when it has no vertices. -/
theorem selectedPatchMatrix_det_complement {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights) :
    ((selectedPatchMatrix S w).toSquareBlock S.patch none).det = 1 := by
  have he : (selectedPatchMatrix S w).toSquareBlock S.patch none = 1 := by
    ext i j
    simp [Matrix.toSquareBlock, Matrix.toSquareBlockProp, Matrix.toBlock,
      selectedPatchMatrix, i.property, Matrix.one_apply, Subtype.ext_iff]
  rw [he, Matrix.det_one]

/-- Only the determinants of the selected Kasteleyn blocks contribute
to `det K_I`; the arbitrary complement pairing has unit determinant. -/
theorem selectedPatchMatrix_det_patches {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights) :
    (selectedPatchMatrix S w).det = ∏ p : Fin t,
      ((selectedPatchMatrix S w).toSquareBlock S.patch (some p)).det := by
  rw [selectedPatchMatrix_det_blocks, Fintype.prod_option,
    selectedPatchMatrix_det_complement, one_mul]

/-- The per-monomial exterior identity for the constructed `K_I`.
Nonvanishing is required only by the source division.
No non-overlap assumption on the vector families is required. -/
theorem firstIntegrationSelectedPatch_exterior_of_det_ne_zero {n t N : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights)
    (hK : (selectedPatchMatrix S w).det ≠ 0)
    (b v : Fin n → GeneratorSpace N) (weight : ℂ) :
    weight • (ExteriorAlgebra.ιMulti ℂ n b * ExteriorAlgebra.ιMulti ℂ n v) =
      (weight / (selectedPatchMatrix S w).det) •
        (ExteriorAlgebra.ιMulti ℂ n
          (fun i => ∑ j, selectedPatchMatrix S w j i • b j) *
          ExteriorAlgebra.ιMulti ℂ n v) :=
  firstIntegrationFat_exterior_identity _ hK b v weight

end TiltedIsing.Impl.RG
