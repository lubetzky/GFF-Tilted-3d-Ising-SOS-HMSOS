-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOutputPin
import TiltedIsing.Impl.RG.TorusFirstStepImageLabelReduction
import TiltedIsing.Impl.RG.TorusFirstStepImagePhaseProduct
import Mathlib.Tactic

/-! # A physical output pin shared by all assignments of a moving BBF history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical

/-- Relabel an exterior word and transport its pinned physical generator to
the corresponding slot. -/
@[expose] def lastMode_movingPermuteOutputPin {Γ : Type*} [Zero Γ] {k : ℕ}
    (σ : Equiv.Perm (Fin k)) (pin : Fin k) :
    {v : Fin k → Γ // v pin = 0} ≃ {v : Fin k → Γ // v (σ.symm pin) = 0} where
  toFun v := ⟨v.val ∘ σ, by simpa only [Function.comp_apply, σ.apply_symm_apply] using v.property⟩
  invFun v := ⟨v.val ∘ σ.symm, v.property⟩
  left_inv v := Subtype.ext (funext fun j => by simp)
  right_inv v := Subtype.ext (funext fun j => by simp)

/-- A lifted exterior line vanishes when the output has the wrong colour. -/
theorem lastMode_ultravioletLiftedExternalEntry_eq_zero_of_wrongColour
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {n : V → ℕ}
    (K : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (cB cW : ℝ)
    (b w : ∀ i, Fin (n i) → HexCoord) (l : FirstTreePatchLabel n)
    (o : Bool) (x : HexCoord) (p q : rgPeriodLattice T.basis) (h : o ≠ !l.2) :
    lastModeUltravioletLiftedExternalEntry K D y cB cW b w l o x p q = 0 := by
  cases ho : o <;> cases hl : l.2 <;> simp_all [lastModeUltravioletLiftedExternalEntry]

/-- For one compatible moving BBF history, sum all assignments to a
physical support in a single period fibre. The same physical generator
has period zero in every assignment. The exterior signs stay inside the
finite permutation sum (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingBBF_assignmentSum_hasSum_at_physicalPin
    {T : RGTorusShape} {m : ℕ} {n t : Fin (m + 1) → ℕ}
    (patch : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (cB cW : ℝ)
    (b w : (v : Fin (m + 1)) → Fin (n v) → HexCoord)
    (hb : ∀ v j, (↑(b v j) : HexCoord ⧸ rgPeriodLattice T.basis) = ((patch v).black j).val.1)
    (hw : ∀ v j, (↑(w v j) : HexCoord ⧸ rgPeriodLattice T.basis) = ((patch v).white j).val.1)
    {q d k : ℕ} (rows cols : Fin q → Σ v, Fin (n v))
    (a : GaussianOccurrenceFamily (Fin (m + 1)) (q + q + k))
    (hr : ∀ i, (rows i).1 = a.blackVertex i) (hc : ∀ j, (cols j).1 = a.whiteVertex j)
    (S : Finset (ForestPair (Fin (m + 1)))) (hS : S ∈ wickSpanningTrees)
    (h : ContractionHistory q S.toList.length)
    (hcompat : ContractionHistoryCompatible S.toList a.blackVertex a.whiteVertex h)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (l : Fin k → FirstTreePatchLabel n)
    (v : Fin k → Fin (2 * d)) (hv : Function.Injective v)
    (pin : Fin k) (x : Fin k → HexCoord)
    (hx : ∀ i, (↑(x i) : HexCoord ⧸ rgPeriodLattice T.basis) = (out (v i)).1) :
    let Γ := rgPeriodLattice T.basis
    let U := Finset.univ.image v
    let C := (torusFirstTreesSelectedCovariance K
      (witnessMovingPhysicalPatchCovariance patch F z y)).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ cols)
    let entry (Z : Fin (m + 1) → Γ) : Matrix (Fin q) (Fin q) ℂ :=
      fun i j => ∑ j', K (cols j).1 j' (cols j).2 *
        lastMode_movingFastPairImage T F z y
          (b (cols j).1 j' + (Z (cols j).1).val)
          (w (rows i).1 (rows i).2 + (Z (rows i).1).val) 0
    let e := torusFirstTreesTransformExternal K
      (torusFirstTreesPhysicalExternalVector patch D y cB cW out)
    let det := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex C s h).det
    let amp (σ : Equiv.Perm (Fin k)) (Z : Fin (m + 1) → Γ) (δ : Fin k → Γ) :=
      ((a.wickSign * (contractionHistorySign h : ℂ)) *
        (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ k (fun i => Pi.single (v (σ i)) 1))) *
        (contractionCovarianceProduct (entry Z) h *
          ∏ i, lastModeUltravioletLiftedExternalEntry (T := T) K D y cB cW b w
            (l i) (out (v (σ i))).2 (x (σ i)) (Z (l i).1.1) (δ (σ i))) * det
    HasSum (fun p : (Fin (m + 1) → Γ) × {δ : Fin k → Γ // δ pin = 0} =>
      ∑ σ, amp σ p.1 p.2.val)
      (∑ label, torusFirstStepBBFCoordinateSummand a C (e ∘ l) U S h label) := by
  intro Γ U C entry e det amp
  rw [sum_labels_eq_sum_perm v hv _
    (torusFirstStepBBFCoordinateSummand_eq_zero_of_coord a C (e ∘ l) U S h)]
  apply hasSum_sum
  intro σ _
  let E := (Equiv.refl (Fin (m + 1) → Γ)).prodCongr (lastMode_movingPermuteOutputPin (Γ := Γ) σ pin)
  have hs := lastMode_movingBBFSummand_hasSum_at_outputPin patch K F z D y cB cW b w hb hw
    rows cols a hr hc S hS h hcompat out l (v ∘ σ) U (σ.symm pin) (x ∘ σ) (fun i => hx (σ i))
  exact (E.hasSum_iff.mpr hs)

/-- Replacing the torus residual determinant by the principal lifted
determinant gives a signed error on the common physical fibre. Each exterior
coordinate is a unit sign, so the unsigned mass of the determinant difference
bounds the error (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingBBF_assignmentSum_residual_le_at_physicalPin
    {T : RGTorusShape} {m : ℕ} {n t : Fin (m + 1) → ℕ}
    (patch : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (cB cW : ℝ)
    (b w : (v : Fin (m + 1)) → Fin (n v) → HexCoord)
    (hb : ∀ v j, (↑(b v j) : HexCoord ⧸ rgPeriodLattice T.basis) = ((patch v).black j).val.1)
    (hw : ∀ v j, (↑(w v j) : HexCoord ⧸ rgPeriodLattice T.basis) = ((patch v).white j).val.1)
    {q d k : ℕ} (rows cols : Fin q → Σ v, Fin (n v))
    (a : GaussianOccurrenceFamily (Fin (m + 1)) (q + q + k))
    (hr : ∀ i, (rows i).1 = a.blackVertex i) (hc : ∀ j, (cols j).1 = a.whiteVertex j)
    (S : Finset (ForestPair (Fin (m + 1)))) (hS : S ∈ wickSpanningTrees)
    (h : ContractionHistory q S.toList.length)
    (hcompat : ContractionHistoryCompatible S.toList a.blackVertex a.whiteVertex h)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (l : Fin k → FirstTreePatchLabel n)
    (v : Fin k → Fin (2 * d)) (hv : Function.Injective v)
    (pin : Fin k) (x : Fin k → HexCoord)
    (hx : ∀ i, (↑(x i) : HexCoord ⧸ rgPeriodLattice T.basis) = (out (v i)).1) :
    let Γ := rgPeriodLattice T.basis
    let U := Finset.univ.image v
    let C := (torusFirstTreesSelectedCovariance K
      (witnessMovingPhysicalPatchCovariance patch F z y)).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ cols)
    let entry (Z : Fin (m + 1) → Γ) : Matrix (Fin q) (Fin q) ℂ :=
      fun i j => ∑ j', K (cols j).1 j' (cols j).2 *
        lastMode_movingFastPairImage T F z y
          (b (cols j).1 j' + (Z (cols j).1).val)
          (w (rows i).1 (rows i).2 + (Z (rows i).1).val) 0
    let e := torusFirstTreesTransformExternal K
      (torusFirstTreesPhysicalExternalVector patch D y cB cW out)
    let det := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex C s h).det
    let I := (Fin (m + 1) → Γ) × {δ : Fin k → Γ // δ pin = 0}
    let planarDet (Z : Fin (m + 1) → Γ) := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex (entry Z) s h).det
    let factor (σ : Equiv.Perm (Fin k)) := (a.wickSign * (contractionHistorySign h : ℂ)) *
      (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ k (fun i => Pi.single (v (σ i)) 1))
    let lines (σ : Equiv.Perm (Fin k)) (p : I) :=
      contractionCovarianceProduct (entry p.1) h *
        ∏ i, lastModeUltravioletLiftedExternalEntry (T := T) K D y cB cW b w
          (l i) (out (v (σ i))).2 (x (σ i)) (p.1 (l i).1.1) (p.2.val (σ i))
    let principal (p : I) := ∑ σ, factor σ * lines σ p * planarDet p.1
    let mass (p : I) := ∑ σ, ‖lines σ p * (det - planarDet p.1)‖
    Summable mass → Summable principal ∧
      ‖(∑ label, torusFirstStepBBFCoordinateSummand a C (e ∘ l) U S h label) -
        ∑' p, principal p‖ ≤ ∑' p, mass p := by
  intro Γ U C entry e det I planarDet factor lines principal mass hm
  let actual (p : I) := ∑ σ, factor σ * lines σ p * det
  let err (p : I) := actual p - principal p
  have hactual : HasSum actual (∑ label, torusFirstStepBBFCoordinateSummand a C (e ∘ l) U S h label) :=
    lastMode_movingBBF_assignmentSum_hasSum_at_physicalPin patch K F z D y cB cW b w hb hw
      rows cols a hr hc S hS h hcompat out l v hv pin x hx
  have hfactor (σ : Equiv.Perm (Fin k)) : ‖factor σ‖ = 1 := by
    have hU : Finset.univ.image (v ∘ σ) = U := by
      ext j
      simp only [U, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨σ i, hi⟩
      · rintro ⟨i, hi⟩
        exact ⟨σ.symm i, by simpa only [σ.apply_symm_apply] using hi⟩
    have hc := congrArg norm (monomialCoord_image_sq (v ∘ σ) (hv.comp σ.injective))
    rw [hU, norm_pow, norm_one] at hc
    let c := (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ k (fun i => Pi.single (v (σ i)) 1))
    change ‖c‖ ^ 2 = 1 at hc
    have hc' : ‖c‖ = 1 := by nlinarith [norm_nonneg c]
    obtain ⟨ε, hε⟩ := a.wickSign_is_unit_sign
    have hu (u : ℤˣ) : ‖(u : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or u with h | h <;> simp [h]
    change ‖(a.wickSign * (contractionHistorySign h : ℂ)) * c‖ = 1
    simp only [norm_mul, hε, hu, hc', mul_one]
  have hbnd (p : I) : ‖err p‖ ≤ mass p := by
    change ‖(∑ σ, factor σ * lines σ p * det) - ∑ σ, factor σ * lines σ p * planarDet p.1‖ ≤ _
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    rw [← mul_sub, mul_assoc, norm_mul, hfactor, one_mul]
  have he := hm.of_norm_bounded hbnd
  have hp : HasSum principal ((∑ label, torusFirstStepBBFCoordinateSummand a C (e ∘ l) U S h label) -
      ∑' p, err p) := (hactual.sub he.hasSum).congr_fun (fun p => by dsimp [err]; abel)
  refine ⟨hp.summable, ?_⟩
  rw [hp.tsum_eq, sub_sub_cancel]
  exact (norm_tsum_le_tsum_norm (hm.of_nonneg_of_le (fun _ => norm_nonneg _) hbnd)).trans
    (Summable.tsum_le_tsum hbnd (hm.of_nonneg_of_le (fun _ => norm_nonneg _) hbnd) hm)

end TiltedIsing.Impl.Transfer
