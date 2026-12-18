-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickSummedRow
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialOccurrenceMass

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialSampler
import Mathlib.Tactic

/-! # Summed samples of the centered Wick channel -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

/-- The retained anchored word is read at the centers. Its first site is
the original retained occurrence, used as the root pivot. -/
@[expose] noncomputable def wickCenteredExternal {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
    (u : WickCenteredCoordinates d root pivot) : RGAnchoredPositionTuple n :=
  ⟨fun i => (((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root pivot).symm
      u).val (Fin.natAdd (q + q) i)).2,
    by
      obtain ⟨y, x⟩ := u
      dsimp only
      rw [← hpin, jetKernelOneStepSpatialEquiv_symm_word, (y root).property, x.property, add_zero]
      rfl⟩

/-- Sum a row after the fixed sample. The sampler is applied to the
grouped signed coefficient at the complete labels. Its order gives the
factor `(t/s)^m.order`, in addition to the contracted-slot factors. -/
theorem wickCenteredRow_sampledMass_le_of_rows [JetSamplingKernel] :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → κ ≤ c →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : InfraredShellData) (k : ℕ),
        JetSamplingKernel.Valid D k →
        ∀ {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {s c₁ cΓ R : ℝ}
          (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ),
        S.HasDisplacementBound R → 0 ≤ R → infraredScale D k ≤ s / 2 →
        ∀ {r q n : ℕ}, n + 1 ≤ 4 →
        ∀ (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
          (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
          (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
          (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
          (a b : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg)
          (K : (i : Fin (r + 1)) →
            {y : Fin (d.words i).length → JetLeg × Pt // (y (pivot i)).2 = 0} → ℂ)
          (N : Fin (r + 1) → ℝ) (j : Fin (n + 1)) (β : JetMultiIndex),
        let t := infraredScale D k
        let f i := (a i).elim 1 (fun _ => R) * s ^ (l i).2.order
        let f' j := (b j).elim 1 (fun _ => R) * s ^ (m j).2.order
        (∀ i j,
          let F (x : Pt) := ‖sineWickCovariance g.value (a i) (b j) (l i, x) (m j, 0)‖ *
            jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
          Summable F ∧ (∑' x, F x) ≤ (c₁ / s) * f i * f' j) →
        let A i (y : {y : Fin (d.words i).length → JetLeg × Pt // (y (pivot i)).2 = 0}) :=
          Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun h => (y.val h).2))) * ‖K i y‖
        (∀ i, Summable (A i)) → (∀ i, ∑' y, A i y ≤ N i) →
        (∑' u : WickCenteredCoordinates d root pivot, ∑' y : Pt,
          let x := wickCenteredExternal d root pivot hpin u
          ENNReal.ofReal (t ^ β.order *
            Real.exp (κ * wickSpatialLength (wickSpatialSites t (jetTaylorOutput x j y)))) *
            ‖wickCenteredRow d h root pivot g.value a b l m K u *
              (jetTaylorMonomial (x.val j) β * (β.order.factorial : ℂ) *
                jetTaylorSampling D k β.order (x.val j) y)‖ₑ) ≤
          ENNReal.ofReal (C * (t / s) ^ β.order *
            ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r *
              ((∏ i, f i) * ∏ j, f' j) * ∏ i, N i)) := by
  obtain ⟨c, hc, hsample⟩ := wickSpatialSample_mass_le
  refine ⟨c, hc, fun κ hκ hc' => ?_⟩
  obtain ⟨C, hC, hsample⟩ := hsample κ hκ hc'
  refine ⟨C, hC, ?_⟩
  intro D k hvalid p g s c₁ cΓ R S hS hR hgap r q n hn d h root pivot hpin
    a b l m K N j β t f f' hline A hAs hN
  let F := wickCenteredRow d h root pivot g.value a b l m K
  let P (u : WickCenteredCoordinates d root pivot) :=
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root pivot).symm u).val
    Real.exp (κ * joinedWickSpatialCost d h.2.val (fun k => (z k).2) s) * ‖F u‖
  obtain ⟨hP, hsum⟩ := wickCenteredRow_joinedMass_le_of_rows S hS hκ.le hR d h root pivot
    a b l m K N hline hAs hN
  have hP₀ u : 0 ≤ P u := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  let E := C * (t / s) ^ β.order
  have hE : 0 ≤ E := by
    have ht : 0 < t := div_pos D.dStar.property (by positivity)
    exact mul_nonneg hC.le (pow_nonneg (div_nonneg ht.le S.scale_pos.le) _)
  calc
    _ ≤ ∑' u : WickCenteredCoordinates d root pivot, ENNReal.ofReal E * ENNReal.ofReal (P u) := by
      apply ENNReal.tsum_le_tsum
      intro u
      let x := wickCenteredExternal d root pivot hpin u
      let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root pivot).symm u).val
      let w := Real.exp (κ * joinedWickSpatialCost d h.2.val (fun i => (z i).2) s)
      have hL : wickSpatialLength (wickSpatialSites s x.val) ≤
          joinedWickSpatialCost d h.2.val (fun i => (z i).2) s :=
        wickSpatialLength_external_le_of_history d h s S.scale_pos.le (fun i => (z i).2)
      change (∑' y : Pt, ENNReal.ofReal (t ^ β.order *
        Real.exp (κ * wickSpatialLength (wickSpatialSites t (jetTaylorOutput x j y)))) *
        ‖F u * (jetTaylorMonomial (x.val j) β * (β.order.factorial : ℂ) *
          jetTaylorSampling D k β.order (x.val j) y)‖ₑ) ≤
        ENNReal.ofReal E * ENNReal.ofReal (w * ‖F u‖)
      simp_rw [enorm_mul (F u), mul_left_comm _ ‖F u‖ₑ]
      rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (Real.exp_nonneg _), ofReal_norm]
      rw [show ENNReal.ofReal E * (ENNReal.ofReal w * ‖F u‖ₑ) =
        ‖F u‖ₑ * ENNReal.ofReal (E * w) by rw [ENNReal.ofReal_mul hE]; ac_rfl]
      apply mul_le_mul_right
      refine (hsample D k hvalid s S.scale_pos hgap n hn x j β).trans ?_
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL hκ.le)) hE)
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg hP₀ hP, ENNReal.ofReal_mul hE]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hsum) _

/-- Complete labels can carry both fixed sampler branches and retained
jet branches with the same unused-field and sibling factorials. -/
theorem wickHistory_normalized_fixedTrim_sum_le_of_branches {r q n k : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (S : Finset (ContractionHistory q k)) (hk : k ≤ q)
    {J : Type*} (T : Finset J) (A : ContractionHistory q k → J → ENNReal)
    (M : J → ℝ) (hM : ∀ j ∈ T, 0 ≤ M j)
    (hA : ∀ h ∈ S, ∀ j ∈ T, A h j ≤ ENNReal.ofReal (M j)) :
    (∑ h ∈ S, ENNReal.ofReal (‖jetKernelOneStepDatumNormalization d‖ /
      ((n.factorial : ℝ) * ((r + 1).factorial : ℝ))) * ∑ j ∈ T, A h j) ≤
      ENNReal.ofReal (((Nat.card (ShortMemoryChildFieldShuffle fun i => (d.words i).length) : ℝ) /
        ((r + 1).factorial : ℝ) / (((q + q + n) - (k + k)).factorial : ℝ)) * ∑ j ∈ T, M j) := by
  apply wickHistory_normalized_ennreal_sum_le_of_completeLabelBound d S hk
  intro h hh
  rw [ENNReal.ofReal_sum_of_nonneg hM]
  exact Finset.sum_le_sum (hA h hh)

end TiltedIsing.Impl.RG.Packet3
