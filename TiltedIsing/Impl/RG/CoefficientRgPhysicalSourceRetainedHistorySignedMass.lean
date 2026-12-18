-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedHistoryCounted
import Mathlib.Tactic

/-! # Summable signed Wick coefficients for the retained sampling row -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The positive counted history estimate bounds the signed sampling
coefficients before grouping them by output sites. Thus the sampled
mass required by the low-field representative can use the actual
endpoint multipliers and an arbitrary unit Wick sign, also with distinct
Gram and spatial scales
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedHistories_signedSampleMass_of_rows_and_moment
    (D : AdaptedInfraredCutoffData) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
      ∀ (j : ℕ) {κ c₁ κGram sGram cGram cΓ : ℝ}
        {g : JetKernelOneStepPairingData D.shell.p},
        let s := infraredScale D.shell j
        SourceRGTreeRowControl g κ s c₁ →
        JetKernelTreeShellControl g κGram sGram cGram cΓ →
        κ ≤ κ₀ → sGram ≤ 1 →
        ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
        (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
        (contracted : Fin (q + q + n)) (source : ℤ × ℤ) (slot : Fin n),
        a.owner contracted = root →
        (hslot : a.owner (sourceRetainedBlock q n slot) = root) →
        let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
          (y (pivot i)).2 = 0}
        let X := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
        let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
        let U := (((i : Fin (r + 1)) → Y i) × X) × (ℤ × ℤ)
        let K (x : ℤ × ℤ) :=
          shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j) (rgIntegerDisplacement x)
        ∀ (E : (i : Fin (r + 1)) → Y i → ℂ) (N : Fin (r + 1) → ℝ)
          (sign : H → ℂ), (∀ h, ‖sign h‖ = 1) →
          let charge (y : Y root) := s *
            ‖rgIntegerDisplacement ((y.val (Fin.cast (congrArg (fun i => (a.words i).length) hslot)
              (a.wordSlot (sourceRetainedBlock q n slot)))).2 - source)‖
          let A (i : Fin (r + 1)) (y : Y i) :=
            if hi : i = root then
              (‖E i y‖ * jetPositionWeight κ s (Fin.cons source (fun l => (y.val l).2))) *
                charge (hi ▸ y)
            else ‖E i y‖ * jetPositionWeight κ s (fun l => (y.val l).2)
          (∀ i, Summable (A i) ∧ (∑' y, A i y) ≤ N i) →
          let F (u : U × H) :=
            let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
              a root pivot).symm u.1.1).val
            let y (l : Fin n) := (z (sourceRetainedBlock q n l)).2
            let z' := Function.update z contracted ((z contracted).1, source)
            let V : Matrix (Fin q) (Fin q) ℂ := fun k v =>
              g.value (z' (sourceBlackBlock q n k)) (z' (sourceWhiteBlock q n v))
            let h := u.2
            let coef := sign h * (K (y slot - u.1.2) - K (source - u.1.2)) *
              (((s ^ 2) ^ r : ℝ) : ℂ) *
              sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val V *
              ∏ i, E i (u.1.1.1 i)
            jetPositionWeight κ s (Fin.cons source (Function.update y slot u.1.2)) * ‖coef‖
          Summable F ∧
            (∑' u, F u) ≤
              (Nat.card (JetKernelOneStepAssignedWickTrees
                (fun v => Nat.card {j : Fin q ⊕ Fin q //
                  Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
                ((cΓ * sGram) ^ (q - r) * (C * (∏ i, N i) * (c₁ * s) ^ r)) := by
  classical
  obtain ⟨C, κ₀, hC, hκ₀, hcount⟩ := sourceRGRetainedHistories_centeredSpatialSum_of_rows_and_moment D
  refine ⟨C, κ₀, hC, hκ₀, ?_⟩
  intro j κ c₁ κGram sGram cGram cΓ g s T S hκ hs r q n a root pivot contracted source slot hcontracted hslot
    Y X H U K E N sign hsign charge A hA F
  have bound := hcount j T S hκ hs a root pivot contracted source slot hcontracted hslot
    (fun i y => ‖E i y‖) N (fun _ _ => norm_nonneg _) hA
  let _ : Fintype H := inferInstance
  have hF (u : U × H) : 0 ≤ F u := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have huv : Summable (fun u : U => ∑ h : H, F (u,h)) ∧
      (∑' u : U, ∑ h : H, F (u,h)) ≤
        (Nat.card (JetKernelOneStepAssignedWickTrees
          (fun v => Nat.card {j : Fin q ⊕ Fin q //
            Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
          ((cΓ * sGram) ^ (q - r) * (C * (∏ i, N i) * (c₁ * s) ^ r)) := by
    simpa only [F, s, K, sourceRetainedBlock, Fin.natAddEmb_apply, norm_mul, norm_prod, hsign, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sq_nonneg s) r), mul_assoc] using bound
  have hg : Summable F :=
    (summable_prod_of_nonneg hF).mpr ⟨fun _ => (hasSum_fintype _).summable,
      by simpa only [tsum_fintype] using huv.1⟩
  refine ⟨hg, ?_⟩
  rw [hg.tsum_prod]
  simpa only [tsum_fintype] using huv.2

/-- The positive counted history estimate bounds the signed sampling
coefficients before grouping them by output sites. Thus the sampled
mass required by the low-field representative can use the actual
endpoint multipliers and an arbitrary unit Wick sign
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedHistories_signedSampleMass_of_moment
    (D : AdaptedInfraredCutoffData) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
      ∀ (j : ℕ) {κ c₁ cΓ : ℝ} {g : JetKernelOneStepPairingData D.shell.p},
        let s := infraredScale D.shell j
        JetKernelTreeShellControl g κ s c₁ cΓ → κ ≤ κ₀ → s ≤ 1 →
        ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
        (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
        (contracted : Fin (q + q + n)) (source : ℤ × ℤ) (slot : Fin n),
        a.owner contracted = root →
        (hslot : a.owner (sourceRetainedBlock q n slot) = root) →
        let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
          (y (pivot i)).2 = 0}
        let X := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
        let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
        let U := (((i : Fin (r + 1)) → Y i) × X) × (ℤ × ℤ)
        let K (x : ℤ × ℤ) :=
          shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j) (rgIntegerDisplacement x)
        ∀ (E : (i : Fin (r + 1)) → Y i → ℂ) (N : Fin (r + 1) → ℝ)
          (sign : H → ℂ), (∀ h, ‖sign h‖ = 1) →
          let charge (y : Y root) := s *
            ‖rgIntegerDisplacement ((y.val (Fin.cast (congrArg (fun i => (a.words i).length) hslot)
              (a.wordSlot (sourceRetainedBlock q n slot)))).2 - source)‖
          let A (i : Fin (r + 1)) (y : Y i) :=
            if hi : i = root then
              (‖E i y‖ * jetPositionWeight κ s (Fin.cons source (fun l => (y.val l).2))) *
                charge (hi ▸ y)
            else ‖E i y‖ * jetPositionWeight κ s (fun l => (y.val l).2)
          (∀ i, Summable (A i) ∧ (∑' y, A i y) ≤ N i) →
          let F (u : U × H) :=
            let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
              a root pivot).symm u.1.1).val
            let y (l : Fin n) := (z (sourceRetainedBlock q n l)).2
            let z' := Function.update z contracted ((z contracted).1, source)
            let V : Matrix (Fin q) (Fin q) ℂ := fun k v =>
              g.value (z' (sourceBlackBlock q n k)) (z' (sourceWhiteBlock q n v))
            let h := u.2
            let coef := sign h * (K (y slot - u.1.2) - K (source - u.1.2)) *
              (((s ^ 2) ^ r : ℝ) : ℂ) *
              sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val V *
              ∏ i, E i (u.1.1.1 i)
            jetPositionWeight κ s (Fin.cons source (Function.update y slot u.1.2)) * ‖coef‖
          Summable F ∧
            (∑' u, F u) ≤
              (Nat.card (JetKernelOneStepAssignedWickTrees
                (fun v => Nat.card {j : Fin q ⊕ Fin q //
                  Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
                ((cΓ * s) ^ (q - r) * (C * (∏ i, N i) * (c₁ * s) ^ r)) := by
  obtain ⟨C, κ₀, hC, hκ₀, hsum⟩ := sourceRGRetainedHistories_signedSampleMass_of_rows_and_moment D
  refine ⟨C, κ₀, hC, hκ₀, ?_⟩
  intro j κ c₁ cΓ g s S hκ hs
  exact hsum j (S.sourceTreeRows hs) S hκ hs

end TiltedIsing.Impl.RG
