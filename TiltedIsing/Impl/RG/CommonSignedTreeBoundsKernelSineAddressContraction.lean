-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineAddressExpansion
public import TiltedIsing.Impl.RG.JetKernelTreeShellControl
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedEndpoint

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedTrim
import TiltedIsing.Impl.RG.JetKernelLocalBound
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelUnits
import Mathlib.Tactic

/-! # Signed expansion of an actual recursive sine address -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The contraction of the actual old-unit input addresses is the
finite signed sum on their mass, slope, quartic and remainder
components. Ordinary finiteness at this fixed positive shell
justifies multilinearity before a uniform incoming estimate is used. -/
theorem KernelChart.sineColorContraction_eq_componentSum_of_finiteAt
    (D : KernelChart) (hD : D.loc = .sine) {j r : ℕ}
    (H : Hist (j + 1)) (R : KernelRoots D.p)
    (d : JetKernelOneStepColorDatum (r + 1))
    (a : Fin (r + 1) → Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) {κ b s c₁ cΓ : ℝ}
    (P : JetKernelTreeShellControl (D.oldUnitPair H) κ s c₁ cΓ) (hb : 0 < b) :
    let K (i : Fin (r + 1)) (u : sineAddressComponents (a i)) :=
      D.sineInputComponent H R (a i) u
    (∀ i u, (K i u).FiniteAt κ b s) →
    let z := KernelChart.z H
    let U := ((R.insert (D.oldLocal H)).insert ((D.kin (j + 1) z).smul (-1))).insert
      ((jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).normalize (1 + z)⁻¹)
    JetKernel.oneStepColorContraction (D.oldUnitPair H) (r + 1) d (fun i => U.term (a i)) =
      JetKernel.finSum (fun u : (i : Fin (r + 1)) → sineAddressComponents (a i) =>
        JetKernel.oneStepColorContraction (D.oldUnitPair H) (r + 1) d (fun i => K i (u i))) := by
  intro K hK z U
  let I (i : Fin (r + 1)) := sineAddressComponents (a i)
  have hsum (i : Fin (r + 1)) : JetKernel.tsum (K i) = U.term (a i) := by
    apply JetKernel.ext_value
    funext n α x
    simpa only [JetKernel.tsum, K, tsum_fintype] using
      ((D.oldUnitSineInput_value_eq_sum hD H R n α x).2 (a i)).symm
  have hn (i : Fin (r + 1)) : (∑' u : I i, (K i u).normAt κ b s) < ⊤ := by
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr (fun u _ => hK i u)
  have he := P.vertex_tsum b hb d I K hn
  simp_rw [hsum] at he
  refine he.trans ?_
  apply JetKernel.ext_value
  funext n α x
  simp only [JetKernel.tsum, JetKernel.finSum, tsum_fintype]
  apply Finset.sum_congr
  · ext u
    simp
  · intro u _
    rfl

/-- At a fixed shell every actual component is finite once the
incoming remainder has finite joined mass. This includes the literal
sine leaves, whose ordinary masses need no uniform bound here. -/
theorem KernelChart.sineInputComponent_finiteAt_of_joined
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (κ b s : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s)
    (hR : ∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤)
    (i : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) (u : sineAddressComponents i) :
    (D.sineInputComponent H R i u).FiniteAt κ b s := by
  let c := (H (Fin.last (j + 1))).1
  let z := KernelChart.z H
  have hSlope (wa : Fin 2 × Fin 2) (v : ℂ) :
      ((sineSlope D.p wa.1 wa.2).smul v).FiniteAt κ b s := by
    unfold JetKernel.FiniteAt
    rw [JetKernel.smul_normAt]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (sineSlope_finiteAt D.p wa.1 wa.2 κ b s)
  rcases i with _ | _ | _ | i
  · change (jetLocalQuartic D.p ((1 + z) ^ 2 * c.2.2)).FiniteAt κ b s
    exact (jetLocalQuartic_normAt_le D.p _ κ b s hs).trans_lt ENNReal.ofReal_lt_top
  · exact hSlope _ _
  · rcases u with w | wa
    · change (jetLocalQuadratic D.p w JetMultiIndex.zero
        ((infraredScale D.shell (j + 1) : ℂ) * c.1 w)).FiniteAt κ b s
      exact (jetLocalQuadratic_normAt_le D.p _ _ _ κ b s hs).trans_lt ENNReal.ofReal_lt_top
    · exact hSlope _ _
  · exact (wickNormAt_le_joinedNormAt (R.term i) κ b s hκ hs.le).trans_lt (hR i)

/-- The actual prepared branching coefficient in new field units
is the same finite component expansion, with the outgoing field
normalization and the original sibling factorial on every component. -/
theorem KernelChart.sinePreparedBranch_eq_componentSum_of_joined
    (D : KernelChart) (hD : D.loc = .sine) {j r : ℕ}
    (H : Hist (j + 1)) (R : KernelRoots D.p)
    (d : JetKernelOneStepColorDatum (r + 2))
    (a : Fin (r + 2) → Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) {κ b s c₁ cΓ : ℝ}
    (P : JetKernelTreeShellControl (D.oldUnitPair H) κ s c₁ cΓ) (hb : 0 < b)
    (hR : ∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤)
    (hne : 1 + KernelChart.z H ≠ 0) :
    let ζ := 1 + KernelChart.z H
    let U := ((R.insert (D.oldLocal H)).insert ((D.kin (j + 1) (KernelChart.z H)).smul (-1))).insert
      ((jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).normalize ζ⁻¹)
    let c := ((r + 2).factorial : ℂ)⁻¹
    (JetKernel.oneStepColorContraction (D.pair H) (r + 2) d
      (fun i => (U.term (a i)).normalize ζ)).smul c =
      JetKernel.finSum (fun u : (i : Fin (r + 2)) → sineAddressComponents (a i) =>
        ((JetKernel.oneStepColorContraction (D.oldUnitPair H) (r + 2) d
          (fun i => D.sineInputComponent H R (a i) (u i))).normalize ζ).smul c) := by
  intro ζ U c
  have h := D.sineColorContraction_eq_componentSum_of_finiteAt hD H R d a P hb
    (fun i u => D.sineInputComponent_finiteAt_of_joined H R κ b s P.kappa_nonneg P.scale_pos hR (a i) u)
  rw [← D.rescale_oldUnitPair H hne, JetKernel.oneStepColorContraction_fieldUnits _ _ _ _ hne, h]
  apply JetKernel.ext_value
  funext n α x
  simp only [JetKernel.finSum, JetKernel.smul, JetKernel.normalize, Finset.mul_sum]
  apply Finset.sum_congr
  · ext u
    simp
  · intro u _
    rfl

end TiltedIsing.Impl.RG.Packet3
