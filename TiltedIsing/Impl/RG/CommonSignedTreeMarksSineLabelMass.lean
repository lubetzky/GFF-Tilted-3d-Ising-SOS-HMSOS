-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineSampledMass
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickJetTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickLabelMass

import Mathlib.Tactic

/-! # Fixed-trim branches at one complete label with a covariance mark -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- The centered marked row with the original jet normalization and
the complete label mask. Its slope leaves are centered before taking
the absolute masses of the line and cofactor marks. -/
@[expose] noncomputable def wickSineLabelledCenteredMarkMass
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} (s : ℝ)
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (g dg : JetKernelOneStepPairingData p)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (α : Fin (q + q + (n + 1)) → JetLeg) (N : ℕ)
    (u : WickCenteredCoordinates d root (wickSinePivot L pivot)) : ENNReal :=
  let l := α ∘ Fin.castAdd (n + 1) ∘ Fin.castAdd q
  let m := α ∘ Fin.castAdd (n + 1) ∘ Fin.natAdd q
  let a i := wickSineAxis L (Fin.castAdd (n + 1) (Fin.castAdd q i))
  let b j := wickSineAxis L (Fin.castAdd (n + 1) (Fin.natAdd q j))
  let B i := wickSineCenteredInput s (wickCompleteLabelMask d mask α) K (L i) (pivot i)
  ENNReal.ofReal (s ^ (jetWordOrder l + jetWordOrder m))⁻¹ *
    wickCenteredMarkedMass d h root (wickSinePivot L pivot) g.value dg.value a b l m B N u

/-- For a compatible complete-label history the retained and each 
sampled branch carry the same charged child slices. The contracted jet
powers cancel the original pairing normalization. Each displaced leaf
pays one radius factor, and the marked activity is linear. -/
theorem wickSineLabelledCenteredMarkMass_trimBranches_le_of_rows [JetSamplingKernel] :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : InfraredShellData) (k : ℕ), JetSamplingKernel.Valid D k →
        ∀ {p : Fin 2 → ℝ × ℝ} {g dg : JetKernelOneStepPairingData p} {s c₁ cΓ R η : ℝ}
          (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
          (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ)),
        S.HasDisplacementBound R → T.HasDisplacementBound R → 0 < R → 0 < η →
        infraredScale D k ≤ s / 2 →
        ∀ {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
          (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
          (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
          (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
          (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
          (K : Fin (r + 1) → JetKernel p) (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
          (α : Fin (q + q + (n + 1)) → JetLeg) (N : ℕ), q ≤ N →
        ∀ (B : Fin (r + 1) → ℝ),
        let t := infraredScale D k
        let P := wickSinePivot L pivot
        let Ppin := wickSinePivot_get_of_retained d L pivot root 0 hpin
        let l := α ∘ Fin.castAdd (n + 1) ∘ Fin.castAdd q
        let m := α ∘ Fin.castAdd (n + 1) ∘ Fin.natAdd q
        let a i := wickSineAxis L (Fin.castAdd (n + 1) (Fin.castAdd q i))
        let b j := wickSineAxis L (Fin.castAdd (n + 1) (Fin.natAdd q j))
        let f i := (a i).elim 1 (fun _ => R) * s ^ (l i).2.order
        let f' j := (b j).elim 1 (fun _ => R) * s ^ (m j).2.order
        let F (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) i j (x : Pt) :=
          ‖sineWickCovariance G (a i) (b j) (l i, x) (m j, 0)‖ *
            jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
        (∀ i j, Summable (F g.value i j) ∧ (∑' x, F g.value i j x) ≤ (c₁ / s) * f i * f' j) →
        (∀ i j, Summable (F dg.value i j) ∧ (∑' x, F dg.value i j x) ≤ ((η * c₁) / s) * f i * f' j) →
        let K' i := wickSineCenteredInput s (wickCompleteLabelMask d mask α) K (L i) (pivot i)
        let A i (y : {y : Fin (d.words i).length → JetLeg × Pt // (y (P i)).2 = 0}) :=
          Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun k => (y.val k).2))) * ‖K' i y‖
        (∀ i, Summable (A i)) → (∀ i, ∑' y, A i y ≤ B i) →
        let M := wickSineLabelledCenteredMarkMass s d h g dg mask K L root pivot α N
        let bound := 250 * η * ((cΓ * s) ^ (q - r) * (2 * c₁ / s) ^ r) *
          (∏ i, (L i).elim 1 (fun _ => R)) * ∏ i, B i
        (∑' u, ENNReal.ofReal (Real.exp (κ * wickSpatialLength
          (wickSpatialSites t (wickCenteredExternal d root P Ppin u).val))) * M u) ≤
            ENNReal.ofReal bound ∧
        (∀ (_hdegree : n + 1 ≤ 4) (j : Fin (n + 1)) (β : JetMultiIndex),
          (∑' u : WickCenteredCoordinates d root P, ∑' y : Pt,
            let x := wickCenteredExternal d root P Ppin u
            ENNReal.ofReal (t ^ β.order * Real.exp (κ *
              wickSpatialLength (wickSpatialSites t (jetTaylorOutput x j y)))) *
              ‖jetTaylorMonomial (x.val j) β * (β.order.factorial : ℂ) *
                jetTaylorSampling D k β.order (x.val j) y‖ₑ * M u) ≤
            ENNReal.ofReal (C * (t / s) ^ β.order * bound)) := by
  obtain ⟨cap, hcap, sample⟩ := wickCenteredMass_sampled_le_joined
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, sample⟩ := sample κ hκ hκcap
  refine ⟨C, hC, ?_⟩
  intro D k hvalid p g dg s c₁ cΓ R η S T hS hT hR hη hgap r q n d h root pivot hpin
    mask K L α N hN B t P Ppin l m a b f f' F hg hdg K' A hAs hB M bound
  let W (u : WickCenteredCoordinates d root P) :=
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root P).symm u).val
    ENNReal.ofReal (Real.exp (κ * joinedWickSpatialCost d h.2.val (fun i => (z i).2) s))
  let J := (s ^ (jetWordOrder l + jetWordOrder m))⁻¹
  have hJ : 0 ≤ J := inv_nonneg.mpr (pow_nonneg S.scale_pos.le _)
  have hterm (u : WickCenteredCoordinates d root P) :
      W u * M u = ENNReal.ofReal J *
        (W u * wickCenteredMarkedMass d h root P g.value dg.value a b l m K' N u) := by
    change W u * (ENNReal.ofReal J * _) = _
    rw [mul_left_comm]
  have hjoined : (∑' u, W u * M u) ≤ ENNReal.ofReal bound := by
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left]
    have H := wickCenteredMarkedMass_joined_le_of_rows S T hS hT hκ.le hR hη
      d h root P a b l m K' N hN B hg hdg hAs hB
    refine (mul_le_mul_right H _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hJ]
    congr 1
    have hslots : (∏ i, f i) * ∏ j, f' j =
        (∏ i, (L i).elim 1 (fun _ => R)) * s ^ (jetWordOrder l + jetWordOrder m) :=
      wickSineAxis_jetFactor_product L R s l m
    let σ := s ^ (jetWordOrder l + jetWordOrder m)
    have hσ : J * σ = 1 := inv_mul_cancel₀ (pow_ne_zero _ S.scale_pos.ne')
    rw [hslots]
    calc
      _ = (J * σ) * bound := by dsimp only [bound, σ]; ring
      _ = _ := by rw [hσ, one_mul]
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  refine ⟨(wickCenteredMass_retained_le_joined d h root P Ppin hκ.le S.scale_pos ht.le
    (hgap.trans (by linarith [S.scale_pos])) M).trans hjoined, ?_⟩
  intro hdegree j β
  refine (sample D k hvalid s S.scale_pos hgap hdegree d h root P Ppin j β M).trans ?_
  rw [ENNReal.ofReal_mul (show 0 ≤ C * (t / s) ^ β.order from
    mul_nonneg hC.le (pow_nonneg (div_nonneg ht.le S.scale_pos.le) _))]
  exact mul_le_mul_right hjoined _

end TiltedIsing.Impl.RG.Packet3
