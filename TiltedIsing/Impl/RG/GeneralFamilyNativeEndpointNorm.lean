-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GeneralFamilyCompactFirstStep
public import TiltedIsing.Impl.RG.GeneralFamilyNativeFirstStepChart
import Mathlib.Tactic

/-! # First-step endpoint conversion at the actual native chart scale -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Dimers Lozenge
open scoped ENNReal NNReal

local instance generalFamilyNativeEndpointOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The bulk first step supplies the undifferentiated anchored coefficient
mass. Converting this mass at the native chart's actual initial scale pays
its inverse-scale factor explicitly. §5.4.1 [`sec:infrared-scales`]. -/
theorem nativeEndpointNorm_of_firstStep
    {F : Family} {β : ℝ} {hβ : β ∈ (F.D.slice β).betaRange}
    {p : ℝ × ℝ} {hp : p ∈ (F.D.slice β).parameterRange}
    (Q : RGCoefficientSplitCertificate (F.D.slice β) β hβ p hp)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (c a : {x : ℝ // 0 < x}) (R C q B : ℝ) (hR : 0 ≤ R)
    (ε : ConditionalRGDegreeParameter) (s κ : {x : ℝ // 0 < x})
    (twist : Fin 3 → ℂ) (A : AdaptedInfraredCutoffData) (hA : A.shell.dStar.val ≤ 1)
    (hdegree : 16 / ε.val ≤ c.val)
    (h : GeneralFamilyFirstStepAt Q L T D firstParametersProfile c a R
      (C*Real.exp (-q*Real.rpow β (2/5))) C B ε s κ twist) :
    let η := a.val/2
    let k : {x : ℝ // 0 < x} := ⟨a.val/8, div_pos a.property (by norm_num)⟩
    let Bnative := initialEndpoint_initialBudget A.shell.dStar.val η C q β
    ∀ sites : ℕ ≃ HexCoord,
      let K := initialEndpoint_bulkSignedKernel Q L T D twist firstParametersProfile.toFun D.d.val sites
      ∃ W : RenormalizedQuasiparticleInteraction,
        W.kernel = initialEndpoint_fermiKernel K (initialEndpoint_fermiPoints D.weights) ∧
        conditionalRGInfraredEndpointNorm ε A.shell.dStar k W.kernel ≤ ENNReal.ofReal Bnative ∧
        InitialEndpointMomentBudget W ε A.shell.dStar k Bnative ∧
        InitialEndpointLocalization W ∧ InitialEndpointScaleGain W ε A.shell.dStar k Bnative := by
  intro η k Bnative sites K
  obtain ⟨_,_,_,_,hsources,hendpoint,_⟩ := h
  obtain ⟨W,_,hkernel,_,_,_,_,hloc,_⟩ := hendpoint sites
  have hzero := (hsources 0 (by simpa using hR)).1
  have hraw := ((hzero.1.1 ∅ 0 0 (by intro e; simp) (by intro e he; simp at he)).1 sites).2.1
  have hraw' : anchoredKernelNorm K a c ≤
      ENNReal.ofReal (C*(C*Real.exp (-q*Real.rpow β (2/5)))) := by
    dsimp only [K, initialEndpoint_bulkSignedKernel]
    rw [initialEndpoint_signedEffectiveKernel_anchoredNorm]
    simpa only [NNReal.coe_zero,add_zero] using hraw
  obtain ⟨_,hη,hmargin⟩ := initialEndpoint_spatialChoices a.val A.shell.dStar.val
    a.property A.shell.dStar.property hA
  have hnormAt (e : ConditionalRGDegreeParameter) (he : 4/e.val ≤ c.val) :
      conditionalRGInfraredEndpointNorm e A.shell.dStar k W.kernel ≤ ENNReal.ofReal Bnative := by
    rw [hkernel]
    have hh := initialEndpoint_norm_le K (initialEndpoint_fermiPoints D.weights)
      e A.shell.dStar k η a c hA hη hmargin he
    exact (hh.trans (mul_le_mul' le_rfl hraw')).trans_eq (ENNReal.ofReal_mul (by positivity)).symm
  have hmain := hnormAt ε ((div_le_div_of_nonneg_right (by norm_num) ε.property.1.le).trans hdegree)
  have hreserve := hnormAt (initialEndpoint_reservedDegreeParameter ε) (by
    change 4/(ε.val/4) ≤ _
    rw [div_div_eq_mul_div]
    norm_num
    exact hdegree)
  exact ⟨W,hkernel,hmain,initialEndpoint_momentBudget W ε A.shell.dStar k Bnative hA hmain,
    hloc,initialEndpoint_scaleGain W ε A.shell.dStar k Bnative hA hreserve⟩

end TiltedIsing.Impl.RG.Weak51

