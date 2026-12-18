-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.Theorem1HmsosReduction
public import TiltedIsing.Frozen.V2.Defs.SosCase
public import TiltedIsing.Frozen.V2.Defs.InterfaceCase
public import TiltedIsing.Frozen.V2.Defs.IsingCase
public import TiltedIsing.Impl.Sos.InteractingWitnessTailStatement
public import TiltedIsing.Impl.Transfer.SosPhysicalDiagonalLaw
public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationInstance
public import TiltedIsing.Impl.Ising.ClusterExpansionTheorem
public import TiltedIsing.Impl.Transfer.InterfaceTheoremConditional
import TiltedIsing.Impl.Transfer.CoefficientRgTheoremMainTheorems
import TiltedIsing.Impl.Transfer.SosCoefficientRgApplication
import TiltedIsing.Impl.Transfer.InterfaceCoefficientRgApplication
import TiltedIsing.Impl.V2.CoefficientRgCore

/-! # Uniform assemblies for SOS, the Interface and full Ising -/

@[expose] public section

namespace TiltedIsing.V2

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Transfer
  TiltedIsing.Impl.Transfer.PhysicalRg TiltedIsing.Impl.Interface TiltedIsing.Impl.Sos
  TiltedIsing.Impl.Ising

local notation "Height" => (ℤ × ℤ → ℤ)
local notation "SectorPredicate" => (ℝ → ℝ → ℝ → StationaryErgodicLozengeLaw → Prop)
local notation "Law" => (ℝ → (ℕ+ → ℕ+ × ℕ+) → ℕ+ → Measure Height)
local notation "effectiveContact" =>
  isingEffectiveInterfacePerturbation TiltedIsing.Impl.ClusterExpansion.rootedPolymerConvergenceInput

/-- A common physical lift of the reconstructed height and the Palm reference law. For
SOS and the two interface applications the coupling and its moments are supplied by the
model reconstruction (Theorem 6.4 [`thm:ising-gff-complete`]; Proposition 6.6 [`prop:physical-height-transfer`]). The local convergence
of its observed rooted marginal uses the same coupling for every winding sequence. -/
def UniformPhysicalHeightCouplingStatement (sector : SectorPredicate) (witnessTail : Prop)
    (law : Law) : Prop :=
  witnessTail →
  ColdUniform (fun β θ₁ θ₂ ↦
    ∀ R : StationaryErgodicLozengeLaw, sector β θ₁ θ₂ R → HmsosMixingLozengeLaw R →
      ∃ Q : ProbabilityMeasure (Height × Height),
        (Q : Measure (Height × Height)).map Prod.fst =
          (hmsosTransferPalmMeasure R).map physicalPalmReferenceHeight ∧
        (∀ v : ℤ × ℤ, MeasurePreserving (hmsosPhysicalPairShift v)
          (Q : Measure _) (Q : Measure _)) ∧
        HmsosStationaryErgodicDisplacement
          ((Q : Measure (Height × Height)).map hmsosTransferDisplacement) ∧
        Integrable (fun p : Height × Height ↦ (hmsosTransferDisplacement p 0 : ℝ) ^ 2)
          (Q : Measure (Height × Height)) ∧
        (∀ z, Integrable (fun p : Height × Height ↦ (p.2 z : ℝ)) (Q : Measure _)) ∧
        ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
          ConvergesLocally (law β Θ) (Q.map hmsosPhysicalRootedHeight : Measure Height))

/-- Compare the flat finite-height Interface law with the untruncated law on each cylinder
using the cutoff error (Theorem 6.3 [`thm:interface-gff-complete`]; Proposition 6.19 [`prop:physical-interface-law`]). -/
def UniformFlatInterfaceCutoffStatement : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ b C : ℝ, 0 ≤ C ∧
    ∀ β : ℝ, 0 < β → b ≤ β →
    ∀ θ₁ θ₂ : ℝ, θ₁ ∈ Set.Icc δ δ⁻¹ → θ₂ ∈ Set.Icc δ δ⁻¹ →
    ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
    ∀ M : ℕ+ → ℕ, Tendsto (fun n : ℕ+ ↦ (M n : ℝ) / ((n : ℕ) : ℝ) ^ 2) atTop atTop →
    ∀ (A : Finset (ℤ × ℤ)) (η : Height),
      ∀ᶠ n : ℕ+ in atTop,
        let E := interfaceHeightCylinder A η
        let P := flatInterfaceLaw β n (Θ n).1 (Θ n).2 (M n)
        P E ≠ ⊤ ∧
          |(P E).toReal - (interfaceRootedHeightLaw β n (Θ n).1 (Θ n).2 E).toReal| ≤
            interfaceHeightCutoffError C Θ M n

/-- Compare the erased flat Ising law at its prescribed cutoff with the rooted
effective-contact Interface law (§6 [`sec:transfer`]). -/
def UniformFlatIsingComparisonStatement : Prop :=
  ColdUniform (fun β θ₁ θ₂ ↦
    ∀ Θ : ℕ+ → ℕ+ × ℕ+, IsAdmissibleWinding θ₁ θ₂ Θ →
    ∀ (A : Finset (ℤ × ℤ)) (η : Height),
      let E := interfaceHeightCylinder A η
      (∀ᶠ n : ℕ+ in atTop, flatIsingLaw β n (Θ n).1 (Θ n).2 E ≠ ⊤) ∧
        Tendsto (fun n : ℕ+ ↦ (flatIsingLaw β n (Θ n).1 (Θ n).2 E).toReal -
          (interfaceCanonicalRootedHeightLawSequence effectiveContact β Θ n E).toReal)
          atTop (𝓝 0))

private theorem convergesLocally_of_cylinderDifferences (P Q : ℕ+ → Measure Height)
    (μ : ProbabilityMeasure Height) (hQ : ConvergesLocally Q μ)
    (hDiff : ∀ (A : Finset (ℤ × ℤ)) (η : Height),
      let E := interfaceHeightCylinder A η
      (∀ᶠ n in atTop, P n E ≠ ⊤) ∧
        Tendsto (fun n ↦ (P n E).toReal - (Q n E).toReal) atTop (𝓝 0)) :
    ConvergesLocally P μ := by
  intro A η
  let E := interfaceHeightCylinder A η
  obtain ⟨hfinite, hD⟩ := hDiff A η
  have hμfinite : (μ : Measure Height) E ≠ ⊤ := measure_ne_top _ _
  have hQReal : Tendsto (fun n ↦ (Q n E).toReal) atTop (𝓝 ((μ : Measure Height) E).toReal) :=
    (ENNReal.tendsto_toReal hμfinite).comp (hQ A η)
  change Tendsto (fun n ↦ (P n E).toReal - (Q n E).toReal) atTop (𝓝 0) at hD
  have hPReal : Tendsto (fun n ↦ (P n E).toReal) atTop (𝓝 ((μ : Measure Height) E).toReal) := by
    simpa only [sub_add_cancel, zero_add] using hD.add hQReal
  have hP := (ENNReal.continuous_ofReal.tendsto ((μ : Measure Height) E).toReal).comp hPReal
  rw [ENNReal.ofReal_toReal hμfinite] at hP
  exact hP.congr' (hfinite.mono fun _ hn ↦ ENNReal.ofReal_toReal hn)

private theorem modelLimit_of_v2Inputs (g : CoefficientRgTheoremV2)
    (hH5 : HmsosPhysicalHeightTransferLocalStatement) (hroot : LocalGffLimitSelfRootStatement)
    {sector : SectorPredicate} {witnessTail : Prop} {law : Law}
    (hC : UniformDiagonalApplicationStatement sector) (htail : witnessTail)
    (hPhysical : UniformPhysicalHeightCouplingStatement sector witnessTail law) :
    ColdUniform (fun β θ₁ θ₂ ↦ ModelLimit θ₁ θ₂ (law β)) := by
  intro δ hδ hδ₁
  obtain ⟨bD, hd⟩ := hC g δ hδ hδ₁
  obtain ⟨bP, hp⟩ := hPhysical htail δ hδ hδ₁
  refine ⟨max bD bP, ?_⟩
  intro β hβ hb θ₁ θ₂ hx hy
  obtain ⟨R, hR, hmix, hm, σ, hσ, Ld, hv, hg, hl⟩ :=
    hd β hβ ((le_max_left _ _).trans hb) θ₁ θ₂ hx hy
  obtain ⟨Q, hPalm, hstat, hdisp, hsq, hcommon, hlocal⟩ :=
    hp β hβ ((le_max_right _ _).trans hb) θ₁ θ₂ hx hy R hR hmix
  obtain ⟨hstationary, hint, hfield⟩ := rootedPhysicalHeightGff_of_v2Inputs hH5 hroot
    R hmix hm σ hσ Ld hv hg hl Q hPalm hstat hdisp hsq hcommon
  exact ⟨Q.map hmsosPhysicalRootedHeight, hstationary, hint, hfield, hlocal⟩

/-- SOS assembly from the native diagonal family and the physical SOS coupling
(§1 [`sec:intro`]; Theorem 6.2 [`thm:sos-gff-complete`]). -/
theorem sosCase_of_v2Inputs (g : CoefficientRgTheoremV2)
    (hH5 : HmsosPhysicalHeightTransferLocalStatement)
    (hC : UniformDiagonalApplicationStatement SosDiagonalReferenceLimit)
    (hD : UniformPhysicalHeightCouplingStatement SosDiagonalReferenceLimit
      SosInteractingWitnessTailStatement (fun β Θ n ↦ sosLaw β n (Θ n).1 (Θ n).2))
    (hroot : LocalGffLimitSelfRootStatement) : ColdUniform SosCase :=
  modelLimit_of_v2Inputs g hH5 hroot hC
    (sosApplication_of_coefficientRgTheorem_and_sosApplications
      (coefficientRgTheorem_of_core (coefficientRgCoreV2_of_v2 g)) sosApplications).2 hD

/-- Interface assembly with a common law for finite cutoffs and the untruncated sequence
(§1 [`sec:intro`]; Theorem 6.3 [`thm:interface-gff-complete`]; Proposition 6.19 [`prop:physical-interface-law`]). -/
theorem interfaceCase_of_v2Inputs (g : CoefficientRgTheoremV2)
    (hH5 : HmsosPhysicalHeightTransferLocalStatement)
    (hC : UniformDiagonalApplicationStatement
      (Sector (interfaceImageMeasure emptyInterfacePerturbation)))
    (hE : UniformPhysicalHeightCouplingStatement
      (Sector (interfaceImageMeasure emptyInterfacePerturbation))
      (Tail (interfaceImageMeasure emptyInterfacePerturbation))
      (fun β Θ n ↦ interfaceRootedHeightLaw β n (Θ n).1 (Θ n).2))
    (hcut : UniformFlatInterfaceCutoffStatement)
    (hroot : LocalGffLimitSelfRootStatement) : ColdUniform InterfaceCase := by
  intro δ hδ hδ₁
  have htail := (interfaceApplication_of_coefficientRgTheorem
    (coefficientRgTheorem_of_core (coefficientRgCoreV2_of_v2 g)) emptyInterfacePerturbation).2
  obtain ⟨bL, hL⟩ := modelLimit_of_v2Inputs g hH5 hroot hC htail hE δ hδ hδ₁
  obtain ⟨bC, C, hC₀, hc⟩ := hcut δ hδ hδ₁
  refine ⟨max bL bC, ?_⟩
  intro β hβ hb θ₁ θ₂ hx hy
  obtain ⟨μ, hstationary, hint, hfield, hlocal⟩ :=
    hL β hβ ((le_max_left _ _).trans hb) θ₁ θ₂ hx hy
  refine ⟨μ, hstationary, hint, hfield, fun Θ hΘ ↦ ⟨?_, hlocal Θ hΘ⟩⟩
  intro M hM
  have hε := interfaceHeightCutoffError_tendsto_zero C θ₁ θ₂
    (hδ.trans_le hx.1) (hδ.trans_le hy.1) Θ hΘ M hM hC₀
  apply convergesLocally_of_cylinderDifferences _ _ μ (hlocal Θ hΘ)
  intro A η
  have htv := hc β hβ ((le_max_right _ _).trans hb) θ₁ θ₂ hx hy Θ hΘ M hM A η
  refine ⟨htv.mono fun _ hn ↦ hn.1, ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.norm_eq_abs] using
    squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) (htv.mono fun _ hn ↦ hn.2) hε

/-- Ising assembly at the effective contact with the full flat-cutoff erasure law
(§1 [`sec:intro`]; Theorem 6.4 [`thm:ising-gff-complete`]). -/
theorem isingCase_of_v2Inputs (g : CoefficientRgTheoremV2)
    (hH5 : HmsosPhysicalHeightTransferLocalStatement)
    (hC : UniformDiagonalApplicationStatement
      (Sector (interfaceImageMeasure effectiveContact)))
    (hE : UniformPhysicalHeightCouplingStatement
      (Sector (interfaceImageMeasure effectiveContact)) (Tail (interfaceImageMeasure effectiveContact))
      (interfaceCanonicalRootedHeightLawSequence effectiveContact))
    (hF : UniformFlatIsingComparisonStatement)
    (hroot : LocalGffLimitSelfRootStatement) : ColdUniform IsingCase := by
  intro δ hδ hδ₁
  have htail := (interfaceApplication_of_coefficientRgTheorem
    (coefficientRgTheorem_of_core (coefficientRgCoreV2_of_v2 g)) effectiveContact).2
  obtain ⟨bL, hL⟩ := modelLimit_of_v2Inputs g hH5 hroot hC htail hE δ hδ hδ₁
  obtain ⟨bF, hf⟩ := hF δ hδ hδ₁
  refine ⟨max bL bF, ?_⟩
  intro β hβ hb θ₁ θ₂ hx hy
  obtain ⟨μ, hstationary, hint, hfield, hlocal⟩ :=
    hL β hβ ((le_max_left _ _).trans hb) θ₁ θ₂ hx hy
  exact ⟨μ, hstationary, hint, hfield, fun Θ hΘ ↦
    convergesLocally_of_cylinderDifferences _ _ μ (hlocal Θ hΘ)
      (hf β hβ ((le_max_right _ _).trans hb) θ₁ θ₂ hx hy Θ hΘ)⟩

/-- The simultaneous Theorem 1 conclusion from the four uniform model conclusions
(§1 [`sec:intro`]). The common lower bound on inverse temperature dominates every model bound. -/
theorem gff_limits_of_v2Cases (hh : ColdUniform HmsosCase) (hs : ColdUniform SosCase)
    (hi : ColdUniform InterfaceCase) (hf : ColdUniform IsingCase) :
    ColdUniform (fun β θ₁ θ₂ ↦
      HmsosCase β θ₁ θ₂ ∧ SosCase β θ₁ θ₂ ∧ InterfaceCase β θ₁ θ₂ ∧ IsingCase β θ₁ θ₂) := by
  intro δ hδ hδ₁
  obtain ⟨bh, h⟩ := hh δ hδ hδ₁
  obtain ⟨bs, s⟩ := hs δ hδ hδ₁
  obtain ⟨bi, i⟩ := hi δ hδ hδ₁
  obtain ⟨bf, f⟩ := hf δ hδ hδ₁
  refine ⟨max (max bh bs) (max bi bf), ?_⟩
  intro β hβ hb θ₁ θ₂ hx hy
  exact ⟨h β hβ (by order) θ₁ θ₂ hx hy, s β hβ (by order) θ₁ θ₂ hx hy,
    i β hβ (by order) θ₁ θ₂ hx hy, f β hβ (by order) θ₁ θ₂ hx hy⟩

end TiltedIsing.V2

end
