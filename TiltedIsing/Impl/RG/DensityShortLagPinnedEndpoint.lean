-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagReferencePrescribedUnit
import TiltedIsing.Impl.RG.RouteBReferencePinnedUVOrdinaryFixedExponent
import TiltedIsing.Impl.RG.RouteBOrdinaryEndpointPreselectionRate
import TiltedIsing.Impl.Reference.NativeColumnCarry

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference Packet7R1
open Weak51 Weak51.FiniteWindow.TwoRun

/-- At the common finite-unit prices, the restored ordinary endpoint
of any pinned reference table is bounded linearly in the coupling. -/
theorem shortLag_restoredEndpoint_le_coupling_of_pinnedUV
    (sp q iPrice gPrice : P188.Pos)
    {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W sp.val s b) (hs : s.val / 2 ≤ 1)
    {κ d r M : ℝ} (hκ : κ ≤ (packet8RouteBItem5PricesAt sp (packet8RouteBEndpointRate sp) q iPrice gPrice).2.2.val)
    (hd : 0 < d) (hr : 0 < r) (hM : 0 ≤ M)
    (hHistory : ∀ i (g : ℂ), ‖g‖ < r →
      let D := packet7C3SelectedChart P i
      ‖nativeStepRatio D g 0‖ ≤ M * ‖g‖ ∧ ‖packet7C3ComplexQuartic D 0 g‖ ≤ M * ‖g‖) :
    ∃ L δ : ℝ, 0 ≤ L ∧ 0 < δ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
      let A := movingNativeChart (P.O i.1 i.2)
      let D := packet7C3SelectedChart P i
      ∀ (V : RouteBReferenceOrders) (bWide : ℝ) (c : Fin 3 → Fin 2 → ℂ) (hfin : ∀ f m hf χ α,
        (∑' q, (((g : ℂ) / (packet7C3Parameters D).discriminant)^q • V f m hf χ α q).variation univ) ≠ ⊤),
      V.PinnedViaUV D → packet7InitialRadius D / 2 ∈ Icc (s.val / (4 * (1 + b*s.val))) (1/2) →
      let X := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A bWide g c V hfin)
      wickJoinedNormAt X.ordinary κ d (infraredScale D.shell 0) ≤ ENNReal.ofReal (L * ‖g‖) := by
  let lo := s.val / (4 * (1 + b*s.val))
  let widths := Icc lo (1/2)
  have hlo : 0 < lo := by dsimp only [lo]; positivity [P.hb, s.property]
  have hpos : widths ⊆ Ioi 0 := fun _ hw => hlo.trans_le hw.1
  obtain ⟨η, hη, hshell, htf, htt, hbf, hbt, hrate⟩ := packet8RouteBEndpointRate_sampling sp
  obtain ⟨a, ha, D₀, hD₀, hOrdAt⟩ :=
    routeBSelected_restoredOrdinaryJoined_of_preselectionRate (hi := 1/2) sp q iPrice gPrice P hlo hs hη
      ((le_min_iff.mp hrate).2) κ hκ d hd
  obtain ⟨γ, hγ, L₀, hL₀, hMassAt⟩ := routeBReferenceOrders_ordinaryMass_linear_of_compactUV_of_exponent
    widths isCompact_Icc hpos η hη hshell htf htt hbf hbt a ha
  let N := d^4 * M + D₀.toReal * L₀ / s.val^2
  let δ := min r (min (γ * s.val^2) (1/(201*(1+M))))
  have hD : 0 < δ := lt_min hr (lt_min (mul_pos hγ (pow_pos s.property _)) (by positivity))
  refine ⟨N, δ, by positivity, hD, ?_⟩
  intro i g hg A D V bWide c hfin hUV hw X
  let u := (g : ℂ) / (packet7C3Parameters D).discriminant
  have hg' : ‖(g : ℂ)‖ < δ := by simpa only [Complex.norm_real] using hg
  obtain ⟨hgr, hγg, hSmall⟩ := lt_min_iff.mp hg' |>.imp_right lt_min_iff.mp
  have hDet := packet7W4_selectedChart_discriminant_ge P i
  have hDetPos : 0 < (packet7C3Parameters D).discriminant := (pow_pos s.property _).trans_le hDet
  have hu : ‖u‖ ≤ ‖g‖ / s.val^2 := by
    rw [show ‖u‖ = ‖g‖ / (packet7C3Parameters D).discriminant by
      simp only [u, norm_div, Complex.norm_real, Real.norm_of_nonneg hDetPos.le]]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos s.property _) hDet
  have huγ : ‖u‖ ≤ γ := hu.trans ((div_le_iff₀ (pow_pos s.property _)).mpr (by simpa only [Complex.norm_real] using hγg.le))
  have hHist := hHistory i (g : ℂ) hgr
  have hz : ‖nativeStepRatio D g 0‖ ≤ 1/201 := by
    refine hHist.1.trans ?_
    have h := (lt_div_iff₀ (by positivity : 0 < 201*(1+M))).mp hSmall
    nlinarith only [h, norm_nonneg (g : ℂ)]
  have hInv : ‖(1 + nativeStepRatio D g 0)⁻¹‖ ≤ 2 :=
    (nativeDivisor_inv_norm_le_of_smallStepRatio D g 0 hz).trans (by norm_num)
  have h := hOrdAt i hw V bWide g c hfin (hz.trans (by norm_num)) hInv
    (fun f hf α q => (hUV f 0 hf Fin.elim0 α q).1)
    (ENNReal.ofReal (L₀ * ‖u‖)) (hMassAt D hw V hUV (norm_nonneg _) huγ)
  refine h.trans ?_
  rw [← ENNReal.ofReal_toReal hD₀, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add (by positivity)
      (mul_nonneg ENNReal.toReal_nonneg (mul_nonneg hL₀.le (norm_nonneg _)))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ d^4 * (M*‖g‖) + D₀.toReal * (L₀ * (‖g‖/s.val^2)) := by
      have hQuartic := hHist.2
      rw [packet7C3ComplexQuartic_real, Complex.norm_real] at hQuartic
      exact add_le_add (mul_le_mul_of_nonneg_left hQuartic (pow_nonneg hd.le _))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hL₀.le) ENNReal.toReal_nonneg)
    _ = N * ‖g‖ := by dsimp only [N]; ring

end TiltedIsing.Impl.RG.Packet3
