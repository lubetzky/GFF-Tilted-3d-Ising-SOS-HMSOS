-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferStatement
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRootedMarginal
import TiltedIsing.Impl.Transfer.HmsosTheoremConditional
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmReferenceLaw
import TiltedIsing.Impl.Transfer.ProperLiftUnconditional

/-! # Common lift versus self-rooting for the Interface physical reconstruction

Lemma 6.15 [`lem:physical-reconstruction`]; §6.1 [`sec:quantitative-coordinate-change`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`].
The coupling `Q` of `lem:physical-reconstruction` and Proposition 6.6 [`prop:physical-height-transfer`] lives in the
COMMON LIFT: its first marginal is the Palm reference height `φ` (rooted by `φ(0) = 0`), its second
marginal is `𝔥 = φ + R` with the same lift, so `𝔥(0) = R(0)` need not vanish. The `S(0) = 0`-rooted
law of the original interface is the self-rooting `h ↦ h - h(0)` of that second marginal, a separate
rerooting assertion (`hmsosPhysicalRootedHeight`; the coordinates `ℤ × ℤ = HexCoord` agree). The
Gaussian test limit transfers along the self-rooting (the `hmsosHasGFFScalingLimit_selfRoot`,
which holds for every integrable coupling, not only for the HMSOS model).

The two lemmas below supply the inputs that the interface assembly needs for that transfer.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris

/-- The rooting event `φ(0) = 0` of a height field is measurable. -/
theorem interfaceMeasurableSet_eval_zero : MeasurableSet {φ : ℤ × ℤ → ℤ | φ 0 = 0} := by
  have h0 : Measurable (fun φ : ℤ × ℤ → ℤ => φ 0) := measurable_pi_apply 0
  exact h0 (measurableSet_singleton (0 : ℤ))

/-- The Palm reference height of the horizontal-face-conditioned lozenge law is rooted by `φ(0) = 0`
(Lemma 6.15 [`lem:physical-reconstruction`]: the physical laws are obtained by "choosing the common lift `φ(0) = 0`"). -/
theorem interfacePalmReferenceHeight_zero_ae (L : StationaryErgodicLozengeLaw) :
    ∀ᵐ φ ∂((hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight), φ 0 = 0 := by
  rw [ae_map_iff hmsosPhysicalPalmReferenceHeight_measurable.aemeasurable
    interfaceMeasurableSet_eval_zero]
  have hev : Measurable (fun M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching =>
      M.val (TiltedIsing.Impl.Lozenge.blackVertex 0)) :=
    (measurable_pi_apply (TiltedIsing.Impl.Lozenge.blackVertex 0)).comp measurable_subtype_coe
  have hS : MeasurableSet {M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching |
      M.val (TiltedIsing.Impl.Lozenge.blackVertex 0) = 2} :=
    hev (measurableSet_singleton (2 : Fin 3))
  unfold hmsosTransferPalmMeasure
  refine Measure.ae_smul_measure ?_ _
  rw [ae_restrict_iff' hS]
  filter_upwards [positive_density_proper_lift_fibers_height_unconditional L] with M hM hroot
  have hgraph := hM.2.2.1
  exact physicalPalmReferenceHeight_zero M hgraph hroot

/-- The common-lift heights are integrable: the self-rooted heights are integrable and the common
lift at the origin equals the displacement `R(0)` (`φ(0) = 0` almost surely), which is square
integrable (§6.1 [`sec:quantitative-coordinate-change`]; the same bookkeeping as the HMSOS assembly). -/
theorem interfaceCommonLiftHeight_integrable
    (Q : ProbabilityMeasure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)))
    (hφ0 : ∀ᵐ p ∂(Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))), p.1 0 = 0)
    (hdisp2 : Integrable (fun p : (ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ) =>
      ((hmsosTransferDisplacement p 0 : ℤ) : ℝ) ^ 2) (Q : Measure _))
    (hrooted : ∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ => (h x : ℝ))
      ((Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))).map hmsosPhysicalRootedHeight)) :
    ∀ z : ℤ × ℤ, Integrable (fun p : (ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ) => (p.2 z : ℝ))
      (Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))) := by
  have hmeas : Measurable (fun p : (ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ) =>
      ((hmsosTransferDisplacement p 0 : ℤ) : ℝ)) :=
    (measurable_of_countable (fun k : ℤ => (k : ℝ))).comp
      (((measurable_pi_apply (0 : ℤ × ℤ)).comp measurable_snd).sub
        ((measurable_pi_apply (0 : ℤ × ℤ)).comp measurable_fst))
  have hdisp : Integrable (fun p : (ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ) =>
      ((hmsosTransferDisplacement p 0 : ℤ) : ℝ)) (Q : Measure _) := by
    refine ((integrable_const (1 : ℝ)).add hdisp2).mono' hmeas.aestronglyMeasurable ?_
    refine ae_of_all _ fun p => ?_
    rw [Real.norm_eq_abs]
    set x : ℝ := ((hmsosTransferDisplacement p 0 : ℤ) : ℝ)
    simp only [Pi.add_apply]
    nlinarith [abs_nonneg x, sq_abs x, sq_nonneg (|x| - 1)]
  have h0 : Integrable (fun p : (ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ) => (p.2 0 : ℝ))
      (Q : Measure _) := by
    apply hdisp.congr
    filter_upwards [hφ0] with p h
    simp [hmsosTransferDisplacement, h]
  intro z
  have hz : Integrable (fun p : (ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ) =>
      (hmsosPhysicalRootedHeight p z : ℝ)) (Q : Measure _) := by
    have hm : Measurable (fun h : ℤ × ℤ → ℤ => (h z : ℝ)) :=
      (measurable_of_countable (fun k : ℤ => (k : ℝ))).comp (measurable_pi_apply z)
    exact (integrable_map_measure hm.aestronglyMeasurable
      hmsosPhysicalRootedHeight_continuous.measurable.aemeasurable).mp (hrooted z)
  refine (hz.add h0).congr (ae_of_all _ fun p => ?_)
  simp [hmsosPhysicalRootedHeight]

/-- Self-rooting preserves the Gaussian scaling limit of the second marginal of the common-lift
coupling (the `hmsosHasGFFScalingLimit_selfRoot`, restated for the Interface). -/
theorem interfaceHasGFFScalingLimit_selfRoot
    (Q : ProbabilityMeasure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)))
    (hint : ∀ z : ℤ × ℤ, Integrable (fun p : (ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ) => (p.2 z : ℝ))
      (Q : Measure _))
    (s : ℝ) (L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hgff : TiltedIsing.HasGFFScalingLimit (Q.map Prod.snd) s L) :
    TiltedIsing.HasGFFScalingLimit (Q.map hmsosPhysicalRootedHeight) s L :=
  hmsosHasGFFScalingLimit_selfRoot Q hint s L hgff

end TiltedIsing.Impl.Transfer

end
