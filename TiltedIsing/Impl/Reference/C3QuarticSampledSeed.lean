-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePhysicalRow
public import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceSampler
public import TiltedIsing.Impl.RG.ReferencePlanarEndpointMarkBound
import TiltedIsing.Impl.Reference.C3QuarticPhaseFreeSeedBound
import TiltedIsing.Impl.RG.ReferencePlanarPhysicalMarkBound
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Trim
import TiltedIsing.Impl.RG.CommonSignedTreeKernelRootReassembly
import Mathlib.Tactic

/-! # The weighted sampled seed and its outgoing field normalization -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The native chirality labels are exchanged precisely on charts whose
physical dispersion matrix has negative determinant. Field colour is
preserved. -/
@[expose] noncomputable def packet7C3SeedLabelEquiv (G : AdaptedInfraredCutoffData) (f : ℕ) :
    (Fin f → Bool × Bool) ≃ (Fin f → Bool × Bool) := by
  classical
  exact if 0 < (referenceLatticeAdaptedMatrix G).det then Equiv.refl _
    else Equiv.piCongrRight fun _ => Equiv.prodCongr (Equiv.swap true false) (Equiv.refl _)

/-- The pinned native coefficients in physical position and flavour coordinates
used by the sampled ordinary seed. -/
@[expose] noncomputable def packet7C3OrdinaryPhysicalCoefficients
    (G : AdaptedInfraredCutoffData)
    (ν : (f : ℕ) → (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    (f : ℕ) → (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ :=
  let e := (nativeUVC3PositionEquiv (packet7C3Parameters G) (packet7InitialRadius G / 2)
    (packet7C3PositionScale_pos G)).symm
  fun f α => (ν f (packet7C3SeedLabelEquiv G f α)).map (fun x => e ∘ x)

/-- Pull back the pinned C.3 endpoint and sample its signed ordered rows
in quasi-momentum coordinates before applying the Taylor trim in
the outgoing field units. -/
@[expose] noncomputable def packet7C3SampledOrdinarySeed
    (G : AdaptedInfraredCutoffData)
    (ν : (f : ℕ) → (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (ζ : ℂ) : JetKernel G.shell.p :=
  letI : JetSamplingKernel := coefficientRgReferenceSampler
  let k := coefficientRgReferenceSampler.kernel G.shell 0
  let A := JetKernel.ofRelative G.shell.p (referencePlanar_markRelative 0 k
    (referencePlanar_endpointMarks (packet7C3OrdinaryPhysicalCoefficients G ν)))
  (A.normalize ζ).trim G.shell 0

/-- At a common positive initial scale, the sampled Taylor-trimmed seed
inherits the weighted variation budget of the pinned C.3 endpoint. The
constants are fixed before the chart and the outgoing field ratio.
Choose the spatial exponent before the degree weight. The latter includes
a reserve for the normalization.
This is the sampled seed estimate used in §5.7.1 [`sec:sharp-source-flow`]. -/
theorem packet7C3SampledOrdinarySeed_norm_le_withSpatialReserve
    (σ T : ℝ) (hσ : 0 < σ) (hT : 1 ≤ T) :
    ∃ a : ℝ → ℝ, (∀ ρ : ℝ, 0 < ρ → 0 < a ρ) ∧
      ∀ κ : ℝ, 0 < κ → ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ ρ : ℝ, 0 < ρ →
      ∀ (G : AdaptedInfraredCutoffData), infraredScale G.shell 0 = σ →
        ‖(packet7C3ScaledPhysicalPosition G).toContinuousLinearMap‖ ≤ T →
      ∀ (ν : (f : ℕ) → (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ),
        (∀ α, ν 0 α = 0) →
        (∀ f α, IsFiniteMeasure (ν f α).variation) →
        (∀ f (hf : 2 ≤ f) α, ∀ᵐ x ∂(ν f α).variation, x (.inl ⟨0, by omega⟩) = 0) →
      ∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1/2 →
        let K := packet7C3SampledOrdinarySeed G ν ζ
        K.IsIrrelevant ∧
        K.normAt η ρ σ ≤ ENNReal.ofReal C *
          ∑' f, ENNReal.ofReal ((a ρ)^f) *
            ∑ α, ∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν f α).variation := by
  letI : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨cS,c,C₀,c₀,hcS,hc,hC₀,hc₀,H⟩ :=
    packet7C3PhaseFree_endpointMark_normAt_le_of_variation
  let B := (2 + 48 / (c₀ * Real.sqrt σ / 2)^4) * C₀
  have hB : 0 < B := by dsimp only [B]; positivity
  let A (ρ : ℝ) := (2*(ρ*2)*Real.sqrt σ)*B
  have hA (ρ : ℝ) (hρ : 0 < ρ) : 0 < A ρ := by dsimp only [A]; positivity
  refine ⟨A,hA,?_⟩
  intro κ hκ
  let L := max 1 (T/σ)
  have hL : 1 ≤ L := le_max_left _ _
  have hLp := zero_lt_one.trans_le hL
  let ξ := min (κ / Real.sqrt L) (c₀ * Real.sqrt σ / 4)
  have hξ : 0 < ξ := lt_min (div_pos hκ (Real.sqrt_pos.mpr hLp)) (by positivity)
  let η := min c (ξ / Real.sqrt σ)
  have hη : 0 < η := lt_min hc (div_pos hξ (Real.sqrt_pos.mpr hσ))
  have hηξ : η * Real.sqrt σ ≤ ξ :=
    (le_div_iff₀ (Real.sqrt_pos.mpr hσ)).mp (min_le_right _ _)
  let C := (3*cS) * ((2+48/η^4) * (σ^(-2 : ℝ) * L^2))
  have hcS' : 0 < cS := zero_lt_one.trans_le hcS
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨η,C,hη,hC,?_⟩
  intro ρ hρ G hscale hpos ν hν0 hfin hpin ζ hζ K
  let a := A ρ
  have ha := hA ρ hρ
  let e := (nativeUVC3PositionEquiv (packet7C3Parameters G) (packet7InitialRadius G / 2)
    (packet7C3PositionScale_pos G)).symm
  have heNorm : ‖e.toContinuousLinearMap‖ ≤ L := by
    have he : (packet7C3ScaledPhysicalPosition G).toContinuousLinearMap =
        σ • e.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro x
      change infraredScale G.shell 0 • e x = σ • e x
      rw [hscale]
    rw [he, norm_smul, Real.norm_of_nonneg hσ.le] at hpos
    exact ((le_div_iff₀ hσ).mpr (by simpa only [mul_comm] using hpos)).trans (le_max_right _ _)
  have hξκ : Real.sqrt L * ξ ≤ κ := by
    rw [mul_comm]
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hLp)).mp (min_le_left _ _)
  let V f α := ν f (packet7C3SeedLabelEquiv G f α)
  let N f α := (V f α).map (fun x => e ∘ x)
  have hLabel (n : ℕ) (α : Fin (n+2) → Fin 4) :=
    referencePlanar_labelConversion_support V
      (fun f α => hfin f (packet7C3SeedLabelEquiv G f α))
      (fun n α _ => hpin (n+2) (by omega) (packet7C3SeedLabelEquiv G (n+2) α)) n α
  have hNFin (n : ℕ) (α : Fin (n+2) → Fin 4) :
      IsFiniteMeasure (referenceTorus_uvLimitMarkMeasure N n α).variation := by
    rw [referencePlanar_positionMap_labelConversion]
    have := (hLabel n α).1
    infer_instance
  have hNPin (n : ℕ) (α : Fin (n+2) → Fin 4) :
      ∀ᵐ x ∂(referenceTorus_uvLimitMarkMeasure N n α).variation, x 0 = 0 := by
    rw [referencePlanar_positionMap_labelConversion]
    exact referencePlanar_positionMap_pin e 0 _ (hLabel n α).2
  have h := H G.shell (coefficientRgReferenceSampler_valid G 0) ξ hξ.le
    (by rw [hscale]; exact min_le_right _ _) η (ρ*2) hη (min_le_left _ _) (by positivity)
    (by rw [hscale]; linarith) G.shell.p N hNFin hNPin
  rw [hscale] at h
  have haE : ENNReal.ofReal (2 * (ρ*2) * Real.sqrt σ) * ENNReal.ofReal B =
      ENNReal.ofReal a := (ENNReal.ofReal_mul (by positivity)).symm
  change (packet7C3PhaseFreeInitialMark G.shell G.shell.p
    (coefficientRgReferenceSampler.kernel G.shell 0) (referencePlanar_endpointMarks N)).IsIrrelevant ∧
    (packet7C3PhaseFreeInitialMark G.shell G.shell.p
      (coefficientRgReferenceSampler.kernel G.shell 0) (referencePlanar_endpointMarks N)).normAt
        η (ρ*2) σ ≤ ENNReal.ofReal (3*cS) * (ENNReal.ofReal (2+48/η^4) *
          (ENNReal.ofReal (σ^(-2 : ℝ)) * ∑' f, (ENNReal.ofReal (2*(ρ*2)*Real.sqrt σ) *
            ENNReal.ofReal B)^f * ∑ α, ∫⁻ x, referencePlanar_steinerWeight ξ x ∂(N f α).variation)) at h
  rw [haE] at h
  let A := JetKernel.ofRelative G.shell.p (referencePlanar_markRelative 0
    (coefficientRgReferenceSampler.kernel G.shell 0) (referencePlanar_endpointMarks N))
  have hK : K = (A.trim G.shell 0).normalize ζ := physicalT2_trim_normalize A G.shell 0 ζ
  have hζ₀ : 1/2 ≤ ‖ζ‖ := by
    have hOne : (1 : ℝ) = ‖ζ + (1-ζ)‖ := by
      rw [show ζ + (1-ζ) = 1 by abel, norm_one]
    have hTriangle := norm_add_le ζ (1-ζ)
    rw [← hOne, norm_sub_rev] at hTriangle
    linarith
  have hInv : ‖ζ⁻¹‖ ≤ 2 := by
    rw [norm_inv, inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  rw [hK]
  refine ⟨h.1.normalize ζ, (normalize_normAt_le_of_degree_reserve _ ζ hρ.le hσ.le
    (by norm_num) hInv).trans (h.2.trans ?_)⟩
  have hWeight := referencePlanar_positionMap_degreeSum_le e ξ κ hξ.le L hL heNorm hξκ
    (ENNReal.ofReal a) V (fun α => hν0 _)
  have hRelabel : (∑' f, ENNReal.ofReal a ^ f *
      ∑ α, ∫⁻ x, referencePlanar_steinerWeight κ x ∂(V f α).variation) =
      ∑' f, ENNReal.ofReal a ^ f *
        ∑ α, ∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν f α).variation := by
    apply tsum_congr
    intro f
    congr 1
    exact (packet7C3SeedLabelEquiv G f).sum_comp
      (fun α => ∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν f α).variation)
  rw [hRelabel] at hWeight
  dsimp only [N]
  simp only [ENNReal.ofReal_pow ha.le]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hWeight))).trans_eq ?_
  dsimp only [C]
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 3*cS),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2+48/η^4),
    ENNReal.ofReal_mul (Real.rpow_nonneg hσ.le _)]
  ac_rfl

/-- At a common positive initial scale, the sampled Taylor-trimmed seed
inherits the weighted variation budget of the pinned C.3 endpoint. The
constants are fixed before the chart and the outgoing field ratio.
The degree weight includes a reserve for the normalization.
This is the sampled seed estimate used in §5.7.1 [`sec:sharp-source-flow`]. -/
theorem packet7C3SampledOrdinarySeed_norm_le
    (σ T ρ : ℝ) (hσ : 0 < σ) (hT : 1 ≤ T) (hρ : 0 < ρ) :
    ∃ a > 0, ∀ κ : ℝ, 0 < κ → ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ (G : AdaptedInfraredCutoffData), infraredScale G.shell 0 = σ →
        ‖(packet7C3ScaledPhysicalPosition G).toContinuousLinearMap‖ ≤ T →
      ∀ (ν : (f : ℕ) → (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ),
        (∀ α, ν 0 α = 0) →
        (∀ f α, IsFiniteMeasure (ν f α).variation) →
        (∀ f (hf : 2 ≤ f) α, ∀ᵐ x ∂(ν f α).variation, x (.inl ⟨0, by omega⟩) = 0) →
      ∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1/2 →
        let K := packet7C3SampledOrdinarySeed G ν ζ
        K.IsIrrelevant ∧
        K.normAt η ρ σ ≤ ENNReal.ofReal C *
          ∑' f, ENNReal.ofReal (a^f) *
            ∑ α, ∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν f α).variation := by
  obtain ⟨a, ha, H⟩ := packet7C3SampledOrdinarySeed_norm_le_withSpatialReserve σ T hσ hT
  refine ⟨a ρ, ha ρ hρ, ?_⟩
  intro κ hκ
  obtain ⟨η, C, hη, hC, h⟩ := H κ hκ
  exact ⟨η, C, hη, hC, h ρ hρ⟩

end TiltedIsing.Impl.Reference
