-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletWeightedSignedCoordinate
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletFiniteMass
import Mathlib.Tactic

/-! # Diameter-weighted moving BBF comparison on physical supports -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical

/-- Specialize the signed comparison for one contraction history to the
engineering diameter of its actual physical exterior support
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingBBF_diameterWeightedCoordinate_le_fullChart
    {T : RGTorusShape} {m : ℕ} {n t : Fin (m + 1) → ℕ}
    (patch : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (cB cW : ℝ)
    (b w : (v : Fin (m + 1)) → Fin (n v) → HexCoord)
    (hb : ∀ v j, (↑(b v j) : HexCoord ⧸ rgPeriodLattice T.basis) = ((patch v).black j).val.1)
    (hw₁ : ∀ v j, (↑(w v j) : HexCoord ⧸ rgPeriodLattice T.basis) = ((patch v).white j).val.1)
    {q d k : ℕ} (rows cols : Fin q → Σ v, Fin (n v))
    (a : GaussianOccurrenceFamily (Fin (m + 1)) (q + q + (k + 1)))
    (hr : ∀ i, (rows i).1 = a.blackVertex i) (hc : ∀ j, (cols j).1 = a.whiteVertex j)
    (S : Finset (ForestPair (Fin (m + 1))))
    (hS : S ∈ wickSpanningTrees) (h : ContractionHistory q S.toList.length)
    (hcompat : ContractionHistoryCompatible S.toList a.blackVertex a.whiteVertex h)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (hout : Function.Injective out) (l : Fin (k + 1) → FirstTreePatchLabel n)
    (cD : ℝ) (hcD : 0 ≤ cD) :
    let Γ := rgPeriodLattice T.basis
    let Q := HexCoord ⧸ Γ
    let support := {U : Finset (Fin (2 * d)) // U.card = k + 1}
    ∀ (v : support → Fin (k + 1) → Fin (2 * d)),
      (∀ U, Function.Injective (v U)) → (∀ U, Finset.univ.image (v U) = U.val) →
    let C := (torusFirstTreesSelectedCovariance K
      (witnessMovingPhysicalPatchCovariance patch F z y)).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ cols)
    let entry (Z : Fin (m + 1) → Γ) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      ∑ v, K (cols j).1 v (cols j).2 * lastMode_movingFastPairImage T F z y
        (b (cols j).1 v + (Z (cols j).1).val)
        (w (rows i).1 (rows i).2 + (Z (rows i).1).val) 0
    let det (M : Matrix (Fin q) (Fin q) ℂ) := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex M s h).det
    let colour (i : Fin (k + 1)) := !(l i).2
    let error (p : ((Fin (m + 1) → Γ) × Q) × (Fin k → HexCoord)) :=
      (contractionCovarianceProduct (entry p.1.1) h * (det C - det (entry p.1.1))) *
        ∏ i, lastModeUltravioletLiftedExternalEntry (T := T) K D y cB cW b w (l i) (colour i)
          (Fin.cons (α := fun _ => HexCoord) (infraredTorusImageEquiv Γ (p.1.2, 0)) p.2 i)
          (p.1.1 (l i).1.1) 0
    ∀ (pin : Fin (k + 1)),
    let Γm := torusFirstStepModePeriodLattice T
    let coord (p : Q) := -torusFirstStepModeQuotientEquiv T p
    let W (U : support) := Real.exp (cD * Real.sqrt (lastModeOutputDiameter Γm (coord ∘ Prod.fst ∘ out) U.val))
    let weight (p : Q × (Fin k → Q)) := Real.exp (cD * Real.sqrt (finiteVolumeJetDiameter Γm
      (coord ∘ Fin.cons (α := fun _ => Q) p.1 p.2)))
    let I (j : Fin (k + 1)) := (Fin (m + 1) → Γ) × {δ : Fin (k + 1) → Γ // δ j = 0}
    let x (i : Fin (2 * d)) := infraredTorusImageEquiv Γ ((out i).1, 0)
    let e := torusFirstTreesTransformExternal K
      (torusFirstTreesPhysicalExternalVector patch D y cB cW out)
    let actual (U : support) :=
      ∑ label, torusFirstStepBBFCoordinateSummand a C (e ∘ l) U.val S h label
    let principal (U : support) (p : I pin) :=
      ∑ σ : Equiv.Perm (Fin (k + 1)),
        ((a.wickSign * (contractionHistorySign h : ℂ)) *
          (monomialBasis d).coord U.val (ExteriorAlgebra.ιMulti ℂ (k + 1)
            (fun i => Pi.single (v U (σ i)) 1))) *
          (contractionCovarianceProduct (entry p.1) h *
            ∏ i, lastModeUltravioletLiftedExternalEntry (T := T) K D y cB cW b w (l i) (out (v U (σ i))).2
              (x (v U (σ i))) (p.1 (l i).1.1) (p.2.val (σ i))) * det (entry p.1)
    let full (p : ((Fin (m + 1) → Γ) × Q) × (Fin k → HexCoord)) :=
      weight (p.1.2, fun i => ↑(p.2 i)) * ‖error p‖
    Summable full ∨ q - S.toList.length = 0 →
    (∀ U, Summable (principal U)) ∧
    ((∑ U, W U * ‖actual U - ∑' p, principal U p‖) ≤ ∑' p, full p) ∧
    (q - S.toList.length = 0 → ∀ U, actual U = ∑' p, principal U p) := by
  intro Γ Q support v hv hU C entry det colour error pin Γm coord W weight I x e actual principal full hs
  have hW (U : support) (σ : Equiv.Perm (Fin (k + 1))) :
      W U = weight ((out (v U (σ 0))).1, fun i => (out (v U (σ i.succ))).1) := by
    have himage : Finset.univ.image (v U ∘ σ) = U.val := by
      rw [← hU U]
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨σ i, hi⟩
      · rintro ⟨i, hi⟩
        exact ⟨σ.symm i, by simpa only [σ.apply_symm_apply] using hi⟩
    have hpos : Fin.cons (α := fun _ => Q) (out (v U (σ 0))).1
        (fun i => (out (v U (σ i.succ))).1) = Prod.fst ∘ out ∘ v U ∘ σ := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    dsimp only [W, weight]
    rw [← himage, lastModeOutputDiameter_image, hpos]
    rfl
  have hOne (U : support) : 1 ≤ W U :=
    Real.one_le_exp (mul_nonneg hcD (Real.sqrt_nonneg _))
  with_reducible exact (lastMode_movingBBF_weightedSignedCoordinate_le_fullChart patch K F z D y cB cW
    b w hb hw₁ rows cols a hr hc S hS h hcompat out hout l weight
    (fun _ => Real.exp_nonneg _) v hv hU pin W hW hOne hs)

end TiltedIsing.Impl.Transfer
