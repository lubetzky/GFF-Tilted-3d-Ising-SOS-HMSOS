-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineJoinedMass

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkJoin
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialSampler
import Mathlib.Tactic

/-! # Retained and sampled branches of a centered marked Wick history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The retained coordinates are fixed through the signed displacement
sum, so the joined weight pays their full outgoing spatial weight. -/
theorem wickCenteredMass_retained_le_joined {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
    {κ s t : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (ht : 0 ≤ t) (hts : t ≤ s)
    (M : WickCenteredCoordinates d root pivot → ENNReal) :
    (∑' u, ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (wickSpatialSites t (wickCenteredExternal d root pivot hpin u).val))) * M u) ≤
      ∑' u,
        let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root pivot).symm u).val
        ENNReal.ofReal (Real.exp (κ * joinedWickSpatialCost d h.2.val (fun k => (z k).2) s)) * M u := by
  apply ENNReal.tsum_le_tsum
  intro u
  let x := (wickCenteredExternal d root pivot hpin u).val
  let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root pivot).symm u).val
  have hx : 0 ≤ wickSpatialLength (wickSpatialSites s x) :=
    (Real.sqrt_nonneg _).trans (sqrt_diam_le_wickSpatialLength _)
  have hw : wickSpatialLength (wickSpatialSites t x) ≤
      joinedWickSpatialCost d h.2.val (fun k => (z k).2) s := by
    calc
      _ ≤ Real.sqrt (t / s) * wickSpatialLength (wickSpatialSites s x) :=
        wickSpatialLength_sites_scale_le ht hs x
      _ ≤ wickSpatialLength (wickSpatialSites s x) :=
        mul_le_of_le_one_left hx (Real.sqrt_le_one.mpr ((div_le_one hs).2 hts))
      _ ≤ _ := wickSpatialLength_external_le_of_history d h s hs.le (fun k => (z k).2)
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw hκ))) _

/-- The fixed sampler pays its spatial cost and its derivative
power from the joined row mass. The positive mass may sum over the
individual marks of a history, so sampling preserves that multiplicity. -/
theorem wickCenteredMass_sampled_le_joined [JetSamplingKernel] :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : InfraredShellData) (k : ℕ),
        JetSamplingKernel.Valid D k → ∀ s : ℝ, 0 < s → infraredScale D k ≤ s / 2 →
        ∀ {r q n : ℕ}, n + 1 ≤ 4 →
        ∀ (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
          (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
          (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
          (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
          (j : Fin (n + 1)) (β : JetMultiIndex)
          (M : WickCenteredCoordinates d root pivot → ENNReal),
        let t := infraredScale D k
        (∑' u : WickCenteredCoordinates d root pivot, ∑' y : Pt,
          let x := wickCenteredExternal d root pivot hpin u
          ENNReal.ofReal (t ^ β.order * Real.exp (κ *
            wickSpatialLength (wickSpatialSites t (jetTaylorOutput x j y)))) *
            ‖jetTaylorMonomial (x.val j) β * (β.order.factorial : ℂ) *
              jetTaylorSampling D k β.order (x.val j) y‖ₑ * M u) ≤
          ENNReal.ofReal (C * (t / s) ^ β.order) *
            ∑' u,
              let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root pivot).symm u).val
              ENNReal.ofReal (Real.exp (κ * joinedWickSpatialCost d h.2.val (fun k => (z k).2) s)) * M u := by
  obtain ⟨cap, hcap, sample⟩ := wickSpatialSample_mass_le
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, sample⟩ := sample κ hκ hκcap
  refine ⟨C, hC, ?_⟩
  intro D k hvalid s hs hgap r q n hn d h root pivot hpin j β M t
  let E := C * (t / s) ^ β.order
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hE : 0 ≤ E := mul_nonneg hC.le (pow_nonneg (div_nonneg ht.le hs.le) _)
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro u
  let x := wickCenteredExternal d root pivot hpin u
  let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root pivot).symm u).val
  have hw : wickSpatialLength (wickSpatialSites s x.val) ≤
      joinedWickSpatialCost d h.2.val (fun k => (z k).2) s :=
    wickSpatialLength_external_le_of_history d h s hs.le (fun k => (z k).2)
  rw [ENNReal.tsum_mul_right, ← mul_assoc, ← ENNReal.ofReal_mul hE]
  apply mul_le_mul_left
  exact (sample D k hvalid s hs hgap n hn x j β).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw hκ.le)) hE))

end TiltedIsing.Impl.RG.Packet3
