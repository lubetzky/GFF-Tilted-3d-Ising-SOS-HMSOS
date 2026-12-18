-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryCounted
import Mathlib.Tactic

/-! # Signed contracted mass of centered source histories -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- At zero retained momenta, the centered tree estimate bounds the actual
signed difference of the two Wick values, with the complex endpoint
coefficients and the physical engineering factor kept inside the norm
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGCenteredHistories_signedContractedMass_of_markedMoment
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ κGram sGram cGram cΓ C b : ℝ}
    (S : SourceRGTreeRowControl g κ s c₁)
    (SGram : JetKernelTreeShellControl g κGram sGram cGram cΓ)
    (hGramScale : sGram ≤ 1) (hC : 0 ≤ C) (hb : 0 < b)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (root : Fin (r + 1)) (pivot : (j : Fin (r + 1)) → Fin (a.words j).length)
    (i l : Fin (a.words root).length) (source : ℤ × ℤ)
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hRL : R ≤ L * s)
    (hD : SGram.HasDisplacementBound R) :
    let Y (j : Fin (r + 1)) := {y : Fin (a.words j).length → JetLeg × (ℤ × ℤ) //
      (y (pivot j)).2 = 0}
    let X := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
    (∀ (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (y : (j : Fin (r + 1)) → Y j) (v : {j : Fin (r + 1) // j ≠ root}),
      ∀ (black : Bool) (u : ℤ × ℤ),
      let row t := sourceRGSelectedAxisRow g κ s
        (jetKernelOneStepParentEndpoints a h root pivot y v t) black u
      Summable row ∧ (∑' t, row t) ≤ C * s * (s * ‖rgIntegerDisplacement u‖)) →
    let U := ((j : Fin (r + 1)) → Y j) × X
    let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
    ∀ (E : (j : Fin (r + 1)) → Y j → ℂ) (N : Fin (r + 1) → ℝ)
      (sign : H → ℂ), (∀ h, ‖sign h‖ = 1) →
      let pos (yx : ((j : Fin (r + 1)) → Y j) × X) :=
        ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
          a root pivot).symm yx).val
      let A (j : Fin (r + 1)) (y : Y j) :=
        ‖E j y‖ * jetPositionWeight κ s (fun t => (y.val t).2)
      let M (y : Y root) := ‖E root y‖ *
        jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s
          (Fin.cons source (fun t => (y.val t).2))
      (∀ j, j ≠ root → Summable (A j) ∧ (∑' y, A j y) ≤ N j) →
      Summable M → (∑' y, M y) ≤ N root →
      let F (u : U × H) :=
        let yx := u.1
        let h := u.2
        let z := pos yx
        let black := sourceRGOccurrenceInBlock (sourceBlackBlock q n) ((a.words root).get i)
        let white := sourceRGOccurrenceInBlock (sourceWhiteBlock q n) ((a.words root).get l)
        let az := z ∘ sourceBlackBlock q n
        let dz := z ∘ sourceWhiteBlock q n
        let az' := sourceShellHistoryMoveSite az black source
        let dz' := sourceShellHistoryMoveSite dz white source
        let V : Matrix (Fin q) (Fin q) ℂ := fun f t => g.value (az f) (dz t)
        let V' : Matrix (Fin q) (Fin q) ℂ := fun f t => g.value (az' f) (dz' t)
        let value (W : Matrix (Fin q) (Fin q) ℂ) :=
          sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val W
        let factor := sign h * (((s ^ 2) ^ r : ℝ) : ℂ) * ∏ j, E j (yx.1 j)
        jetPositionWeight κ s (Fin.cons source (fun t => (z (sourceRetainedBlock q n t)).2)) *
          ‖factor * value V - factor * value V'‖
      Summable F ∧
        (∑' u, F u) ≤
          (Nat.card (JetKernelOneStepAssignedWickTrees
            (fun v => Nat.card {j : Fin q ⊕ Fin q //
              Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
            ((cΓ * sGram) ^ (q - r) * ((4 * L + 2) * (2 / b ^ 2) * (∏ j, N j) *
              (max C c₁ * s) ^ r)) := by
  classical
  intro Y X hrow U H E N sign hsign pos A M hA hM hsum F
  have hLs := mul_nonneg hL S.scale_pos.le
  have h := sourceRGCenteredHistories_spatialSum_of_markedMoment
    S SGram hGramScale hC hb a root pivot i l source (fun _ => 0)
    (B := 0) le_rfl hR hL (fun _ => by simp) hLs hRL hD hrow
    (fun j y => ‖E j y‖) N (fun _ _ => norm_nonneg _) hA hM hsum
  let _ : Fintype H := inferInstance
  have hF (u : U × H) : 0 ≤ F u := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hnorm (x y : ℂ) (h : H) (u : U) :
      ‖(sign h * (((s ^ 2) ^ r : ℝ) : ℂ) * ∏ j, E j (u.1 j)) * x -
        (sign h * (((s ^ 2) ^ r : ℝ) : ℂ) * ∏ j, E j (u.1 j)) * y‖ =
        ((s ^ 2) ^ r * ‖x - y‖) * ∏ j, ‖E j (u.1 j)‖ := by
    rw [← mul_sub, norm_mul, norm_mul, norm_mul, hsign, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sq_nonneg s) r), norm_prod]
    ring
  have hphase (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (v w : Fin (q + q + n)) :
      Complex.exp (Complex.I * (sourceRGMarkedRetainedAngle z v w source (fun _ => 0) : ℂ)) = 1 := by
    have helim (t : Option (Fin n)) : t.elim (0 : ℝ) (fun _ => 0) = 0 := by
      cases t <;> rfl
    simp only [sourceRGMarkedRetainedAngle, inner_zero_left, helim, sub_zero,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  let P (yx : U) (h : H) : ℝ :=
    let z := pos yx
    let black := sourceRGOccurrenceInBlock (sourceBlackBlock q n) ((a.words root).get i)
    let white := sourceRGOccurrenceInBlock (sourceWhiteBlock q n) ((a.words root).get l)
    let az := z ∘ sourceBlackBlock q n
    let dz := z ∘ sourceWhiteBlock q n
    let az' := sourceShellHistoryMoveSite az black source
    let dz' := sourceShellHistoryMoveSite dz white source
    let V : Matrix (Fin q) (Fin q) ℂ := fun f t => g.value (az f) (dz t)
    let V' : Matrix (Fin q) (Fin q) ℂ := fun f t => g.value (az' f) (dz' t)
    let value (W : Matrix (Fin q) (Fin q) ℂ) :=
      sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val W
    jetPositionWeight κ s (Fin.cons source (fun t => (z (sourceRetainedBlock q n t)).2)) *
      ((s ^ 2) ^ r * ‖value V - value V'‖) * ∏ j, ‖E j (yx.1 j)‖
  have heq (u : U) (h : H) : F (u, h) = P u h := by
    dsimp only [F, P]
    rw [hnorm]
    exact (mul_assoc _ _ _).symm
  have huv : Summable (fun u : U => ∑ h : H, F (u,h)) ∧
      (∑' u : U, ∑ h : H, F (u,h)) ≤
          (Nat.card (JetKernelOneStepAssignedWickTrees
            (fun v => Nat.card {j : Fin q ⊕ Fin q //
              Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
            ((cΓ * sGram) ^ (q - r) * ((4 * L + 2) * (2 / b ^ 2) * (∏ j, N j) *
              (max C c₁ * s) ^ r)) := by
    simp only [heq]
    simpa only [P, pos, hphase, one_mul] using h
  have hg : Summable F :=
    (summable_prod_of_nonneg hF).mpr ⟨fun _ => (hasSum_fintype _).summable,
      by simpa only [tsum_fintype] using huv.1⟩
  refine ⟨hg, ?_⟩
  rw [hg.tsum_prod]
  simpa only [tsum_fintype] using huv.2

end TiltedIsing.Impl.RG
