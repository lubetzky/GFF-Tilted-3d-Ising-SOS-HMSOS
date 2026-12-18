-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedTail
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedMember
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionTorusReceive
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionTorusWhite
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberScale
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartCorrection
import TiltedIsing.Impl.Transfer.LastModeSourceFormula
import Mathlib.Tactic

/-! # Weighted nonzero-image marks for a twisted plane resolvent

At a pinned root, the principal receiver uses the zero-period image. The remaining torus receiver
images are bounded directly by the weighted plane resolvent mass. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- A submultiplicative spatial weight turns convolution into a product bound on weighted `ℓ¹`
mass. -/
theorem uvKernelConv_weighted_l1 {w : Pt → ℝ} (hw1 : ∀ z, 1 ≤ w z)
    (hwm : ∀ x y, w (x + y) ≤ w x * w y) {f g : Pt → ℂ}
    (hf : Summable (fun z => w z * ‖f z‖))
    (hg : Summable (fun z => w z * ‖g z‖)) :
    Summable (fun z => w z * ‖uvKernelConv f g z‖) ∧
      (∑' z, w z * ‖uvKernelConv f g z‖) ≤
        (∑' z, w z * ‖f z‖) * (∑' z, w z * ‖g z‖) := by
  let A : Pt → ℂ := fun z => ((w z * ‖f z‖ : ℝ) : ℂ)
  let B : Pt → ℂ := fun z => ((w z * ‖g z‖ : ℝ) : ℂ)
  have hwpos (z : Pt) : 0 ≤ w z := (zero_le_one.trans (hw1 z))
  have hAnorm (z : Pt) : ‖A z‖ = w z * ‖f z‖ := by
    change ‖((w z * ‖f z‖ : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hwpos z) (norm_nonneg _))]
  have hBnorm (z : Pt) : ‖B z‖ = w z * ‖g z‖ := by
    change ‖((w z * ‖g z‖ : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hwpos z) (norm_nonneg _))]
  have hA : Summable (fun z => ‖A z‖) := by simpa only [hAnorm] using hf
  have hB : Summable (fun z => ‖B z‖) := by simpa only [hBnorm] using hg
  have hApos : UVKernelNonneg A := by
    change UVKernelNonneg (fun z => ((w z * ‖f z‖ : ℝ) : ℂ))
    exact uvKernelNonneg_of_real_nonneg (fun z => mul_nonneg (hwpos z) (norm_nonneg _))
  have hBpos : UVKernelNonneg B := by
    change UVKernelNonneg (fun z => ((w z * ‖g z‖ : ℝ) : ℂ))
    exact uvKernelNonneg_of_real_nonneg (fun z => mul_nonneg (hwpos z) (norm_nonneg _))
  have hfle (z : Pt) : ‖f z‖ ≤ w z * ‖f z‖ := by
    calc ‖f z‖ = 1 * ‖f z‖ := by rw [one_mul]
      _ ≤ w z * ‖f z‖ := mul_le_mul_of_nonneg_right (hw1 z) (norm_nonneg _)
  have hgle (z : Pt) : ‖g z‖ ≤ w z * ‖g z‖ := by
    calc ‖g z‖ = 1 * ‖g z‖ := by rw [one_mul]
      _ ≤ w z * ‖g z‖ := mul_le_mul_of_nonneg_right (hw1 z) (norm_nonneg _)
  have hf₀ : Summable (fun z => ‖f z‖) :=
    hf.of_nonneg_of_le (fun _ => norm_nonneg _) hfle
  have hg₀ : Summable (fun z => ‖g z‖) :=
    hg.of_nonneg_of_le (fun _ => norm_nonneg _) hgle
  have hconv := uvKernelConv_l1 hA hB
  have hpoint (z : Pt) : w z * ‖uvKernelConv f g z‖ ≤ ‖uvKernelConv A B z‖ := by
    have hs := uvKernelConv_slice_summable hf₀ hg₀ z
    have hsA := uvKernelConv_slice_summable hA hB z
    have hsTerm : Summable (fun u => ‖f (z - u) * g u‖) := by
      simpa only [norm_mul] using hs
    have hnorm : ‖uvKernelConv f g z‖ ≤
        ∑' u, ‖f (z - u)‖ * ‖g u‖ := by
      unfold uvKernelConv
      calc
        ‖∑' u, f (z - u) * g u‖ ≤ ∑' u, ‖f (z - u) * g u‖ :=
          norm_tsum_le_tsum_norm hsTerm
        _ = ∑' u, ‖f (z - u)‖ * ‖g u‖ := by simp only [norm_mul]
    calc
      w z * ‖uvKernelConv f g z‖ ≤
          w z * ∑' u, ‖f (z - u)‖ * ‖g u‖ :=
        mul_le_mul_of_nonneg_left hnorm (hwpos z)
      _ = ∑' u, w z * (‖f (z - u)‖ * ‖g u‖) := (tsum_mul_left).symm
      _ ≤ ∑' u, ‖A (z - u)‖ * ‖B u‖ := by
        refine Summable.tsum_le_tsum (fun u => ?_) (hs.mul_left _) hsA
        have hw : w z ≤ w (z - u) * w u := by
          simpa only [sub_add_cancel] using hwm (z - u) u
        calc
          w z * (‖f (z - u)‖ * ‖g u‖) ≤
              (w (z - u) * w u) * (‖f (z - u)‖ * ‖g u‖) :=
            mul_le_mul_of_nonneg_right hw (by positivity)
          _ = (w (z - u) * ‖f (z - u)‖) * (w u * ‖g u‖) := by ring
          _ = ‖A (z - u)‖ * ‖B u‖ := by rw [hAnorm, hBnorm]
      _ = ‖uvKernelConv A B z‖ := (hApos.conv_norm hBpos z).symm
  have hmass : Summable (fun z => w z * ‖uvKernelConv f g z‖) :=
    hconv.1.of_nonneg_of_le (fun z => mul_nonneg (hwpos z) (norm_nonneg _)) hpoint
  refine ⟨hmass, ?_⟩
  calc
    ∑' z, w z * ‖uvKernelConv f g z‖ ≤ ∑' z, ‖uvKernelConv A B z‖ :=
      hmass.tsum_le_tsum hpoint hconv.1
    _ ≤ (∑' z, ‖A z‖) * ∑' z, ‖B z‖ := hconv.2
    _ = (∑' z, w z * ‖f z‖) * ∑' z, w z * ‖g z‖ := by
      simp_rw [hAnorm, hBnorm]

/-- The undifferentiated plane line has the same weighted bound at the resolvent's half scale. -/
theorem uvSectionPlaneLine_halfScale_weighted_l1
    (O : AdaptedInfraredCutoffData) {κ s Cint Cgram : ℝ}
    (Gc : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram) (f : Fin 2) :
    Summable (fun z : Pt => jetKernelOneStepLineWeight κ (s / 2) z *
      ‖uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero z‖) ∧
      (∑' z : Pt, jetKernelOneStepLineWeight κ (s / 2) z *
        ‖uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero z‖) ≤ Cint / s := by
  have hzero : vacuumPlanarSectionDiagonal O 0 = movingNativeCorrectionSymbol O := rfl
  have hfull : Summable (fun z : Pt =>
      ‖uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero z‖ *
        jetKernelOneStepLineWeight κ s z) := by
    simpa only [uvSectionPlaneLine, hzero] using
      Gc.line_summable (jetBlackLabel f, JetMultiIndex.zero)
        (jetWhiteLabel f, JetMultiIndex.zero)
  have hfullMass : (∑' z : Pt,
      ‖uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero z‖ *
        jetKernelOneStepLineWeight κ s z) ≤ Cint / s := by
    have hz : JetMultiIndex.zero.order = 0 := rfl
    simpa only [uvSectionPlaneLine, hzero, zero_add, hz, pow_zero, mul_one] using
      Gc.line_bound (jetBlackLabel f, JetMultiIndex.zero)
        (jetWhiteLabel f, JetMultiIndex.zero)
  have hweight (z : Pt) : jetKernelOneStepLineWeight κ (s / 2) z ≤
      jetKernelOneStepLineWeight κ s z := by
    unfold jetKernelOneStepLineWeight
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ Gc.kappa_nonneg
    apply Real.sqrt_le_sqrt
    have hs : s / 2 ≤ s := by linarith [Gc.scale_pos]
    exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
  have hhalf : Summable (fun z : Pt => jetKernelOneStepLineWeight κ (s / 2) z *
      ‖uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero z‖) := by
    exact Summable.of_nonneg_of_le
      (f := fun z : Pt => ‖uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero z‖ *
        jetKernelOneStepLineWeight κ s z)
      (g := fun z : Pt => jetKernelOneStepLineWeight κ (s / 2) z *
        ‖uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero z‖)
      (fun z => mul_nonneg (jetKernelOneStepLineWeight_nonneg _ _ _)
        (norm_nonneg (uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero z)))
      (fun z => by
        calc
          jetKernelOneStepLineWeight κ (s / 2) z *
              ‖uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero z‖ ≤
            jetKernelOneStepLineWeight κ s z *
              ‖uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero z‖ :=
            mul_le_mul_of_nonneg_right (hweight z) (norm_nonneg _)
          _ = ‖uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero z‖ *
              jetKernelOneStepLineWeight κ s z := by ring)
      hfull
  have hhalfMass := hhalf.tsum_le_tsum
    (fun z => by
      calc
        jetKernelOneStepLineWeight κ (s / 2) z *
            ‖uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero z‖ ≤
          jetKernelOneStepLineWeight κ s z *
            ‖uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero z‖ :=
          mul_le_mul_of_nonneg_right (hweight z) (norm_nonneg _)
        _ = ‖uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero z‖ *
            jetKernelOneStepLineWeight κ s z := by ring) hfull
  exact ⟨hhalf, hhalfMass.trans hfullMass⟩

/-- The white receiver kernel `ρ ⋆ c` has a weighted mass bounded by the product of the member's
resolvent mass and the plane line mass. -/
theorem uvSection_memberWhiteResolventConvolution_weighted_l1
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {κ s Cint Cgram : ℝ}
    (Gc : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    {ε : ConditionalRGDegreeParameter} {b ρ δ Cg Ci' Cg' Cp' : ℝ}
    (hCaps : VacuumPlanarMemberScaleCaps ε s b ρ δ Cint Cg Ci' Cg' Cp')
    (hCi' : 0 ≤ Ci') (hscale : (sourceFastSetup S.family S.member).s0.val = s)
    (hy : ‖(sourceFastSetup S.family S.member).y‖ ≤ s) (f : Fin 2) :
    Summable (fun z : Pt => jetKernelOneStepLineWeight κ (s / 2) z *
      ‖uvKernelConv
        (uvKernelRes (fun z => -uvSectionReducedKernel
          (sourceFastSetup S.family S.member) O f z))
        (uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero) z‖) ∧
      (∑' z : Pt, jetKernelOneStepLineWeight κ (s / 2) z *
        ‖uvKernelConv
          (uvKernelRes (fun z => -uvSectionReducedKernel
            (sourceFastSetup S.family S.member) O f z))
          (uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero) z‖) ≤
        2 * (Cint / s) := by
  obtain ⟨hρ, hρmass⟩ := uvSectionResolvent_weighted_l1_of_memberScaleCaps
    (sourceFastSetup S.family S.member) O Gc hCaps hCi' hscale hy f
  obtain ⟨hc, hcmass⟩ := uvSectionPlaneLine_halfScale_weighted_l1 O Gc f
  have hweight : ∀ z : Pt, 1 ≤ jetKernelOneStepLineWeight κ (s / 2) z :=
    fun z => one_le_jetKernelOneStepLineWeight Gc.kappa_nonneg z
  have hsub : ∀ x y : Pt,
      jetKernelOneStepLineWeight κ (s / 2) (x + y) ≤
        jetKernelOneStepLineWeight κ (s / 2) x * jetKernelOneStepLineWeight κ (s / 2) y :=
    jetKernelOneStepLineWeight_add_le Gc.kappa_nonneg (half_pos Gc.scale_pos).le
  obtain ⟨hconv, hconvMass⟩ := uvKernelConv_weighted_l1 hweight hsub hρ hc
  have hcmassNonneg : 0 ≤ ∑' z : Pt,
      jetKernelOneStepLineWeight κ (s / 2) z *
        ‖uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero z‖ :=
    tsum_nonneg (fun z => mul_nonneg (jetKernelOneStepLineWeight_nonneg _ _ _)
      (norm_nonneg _))
  refine ⟨hconv, ?_⟩
  exact hconvMass.trans (mul_le_mul hρmass hcmass hcmassNonneg (by norm_num))

/-- A unit-modulus twist preserves the weighted resolvent mass, so every nonzero period image at a
quarter-systole receiver has exponentially small total mass. The `√2` loss converts the Euclidean
systole to the product norm used by the line weight. -/
theorem uvSection_twistedResolvent_nonzeroImage_mass_le
    (T : RGTorusShape) (κ s M : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (τ ρ : Pt → ℂ) (hτ : ∀ z, ‖τ z‖ = 1)
    (hρ : Summable (fun z : Pt => jetKernelOneStepLineWeight κ (s / 2) z * ‖ρ z‖))
    (hρmass : (∑' z : Pt, jetKernelOneStepLineWeight κ (s / 2) z * ‖ρ z‖) ≤ M)
    (q : Pt) (hq : momentumNorm (rgIntegerDisplacement q) ≤ vacuumTreeSystole T / 4) :
    Summable (fun γ : {γ : Γ[T] // γ ≠ 0} => ‖τ (q + γ.val) * ρ (q + γ.val)‖) ∧
      ∑' γ : {γ : Γ[T] // γ ≠ 0}, ‖τ (q + γ.val) * ρ (q + γ.val)‖ ≤
        M * Real.exp (-κ * Real.sqrt ((s / 2) *
          (3 * vacuumTreeSystole T / (4 * Real.sqrt 2)))) := by
  have hweighted : Summable (fun z : Pt =>
      jetKernelOneStepLineWeight κ (s / 2) z * ‖τ z * ρ z‖) := by
    simpa only [norm_mul, hτ, one_mul] using hρ
  have hmass : (∑' z : Pt,
      jetKernelOneStepLineWeight κ (s / 2) z * ‖τ z * ρ z‖) ≤ M := by
    simpa only [norm_mul, hτ, one_mul] using hρmass
  exact uvSection_periodNonzero_tail_le T κ s M hκ hs (fun z => τ z * ρ z)
    hweighted hmass q hq

/-- The torus coset resolvent at a pinned root differs from its zero-period plane value by at most
the weighted nonzero-image tail. This is the root-slot mark used in the field receiver comparison. -/
theorem uvKernelCosetSum_rootImage_error_le
    (T : RGTorusShape) (κ s M : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (τ ρ : Pt → ℂ) (hτ : ∀ z, ‖τ z‖ = 1)
    (hρ : Summable (fun z : Pt => jetKernelOneStepLineWeight κ (s / 2) z * ‖ρ z‖))
    (hρmass : (∑' z : Pt, jetKernelOneStepLineWeight κ (s / 2) z * ‖ρ z‖) ≤ M)
    (q : Pt) (hq : momentumNorm (rgIntegerDisplacement q) ≤ vacuumTreeSystole T / 4) :
    ‖(∑' γ : Γ[T], τ (q + γ.val) * ρ (q + γ.val)) - τ q * ρ q‖ ≤
      M * Real.exp (-κ * Real.sqrt ((s / 2) *
        (3 * vacuumTreeSystole T / (4 * Real.sqrt 2)))) := by
  let I (γ : Γ[T]) := τ (q + γ.val) * ρ (q + γ.val)
  let Z := {γ : Γ[T] // γ ≠ 0}
  have hρnorm : Summable (fun z : Pt => ‖ρ z‖) := by
    have hle (z : Pt) : ‖ρ z‖ ≤
        jetKernelOneStepLineWeight κ (s / 2) z * ‖ρ z‖ := by
      calc
        ‖ρ z‖ = 1 * ‖ρ z‖ := by rw [one_mul]
        _ ≤ jetKernelOneStepLineWeight κ (s / 2) z * ‖ρ z‖ :=
          mul_le_mul_of_nonneg_right
            (one_le_jetKernelOneStepLineWeight (κ := κ) (s := s / 2) hκ z)
            (norm_nonneg (ρ z))
    exact hρ.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have hρsum : Summable ρ := Summable.of_norm hρnorm
  have hρshift : Summable (fun z : Pt => ρ (z + q)) :=
    (Equiv.addRight q).summable_iff.mpr hρsum
  have hshift : Summable (fun z : Pt => τ (z + q) * ρ (z + q)) := by
    apply Summable.of_norm
    have hρshiftNorm : Summable (fun z : Pt => ‖ρ (z + q)‖) := hρshift.norm
    simpa only [norm_mul, hτ, one_mul] using hρshiftNorm
  have hfullRaw : Summable (fun γ : Γ[T] =>
      τ (γ.val + q) * ρ (γ.val + q)) := by
    exact hshift.comp_injective (by
      intro a b hab
      exact Subtype.ext hab)
  have hfull : Summable I := by
    simpa only [I, add_comm] using hfullRaw
  have htail := uvSection_twistedResolvent_nonzeroImage_mass_le T κ s M hκ hs τ ρ
    hτ hρ hρmass q hq
  have hdecomp := hfull.tsum_eq_add_tsum_ite 0
  have hsub : (∑' γ : Z, I γ.val) = (∑' γ : Γ[T], I γ) - I 0 := by
    refine (tsum_subtype {γ | γ ≠ 0} I).trans ?_
    have hi (γ : Γ[T]) : Set.indicator {γ | γ ≠ 0} I γ =
        if γ = 0 then 0 else I γ := by
      by_cases hγ : γ = 0 <;> simp [Set.indicator, hγ]
    simp_rw [hi]
    exact (eq_sub_iff_add_eq').mpr hdecomp.symm
  calc
    ‖(∑' γ : Γ[T], τ (q + γ.val) * ρ (q + γ.val)) - τ q * ρ q‖ =
        ‖(∑' γ : Γ[T], I γ) - I 0‖ := by simp [I]
    _ = ‖∑' γ : Z, I γ.val‖ := by rw [hsub]
    _ ≤ ∑' γ : Z, ‖I γ.val‖ := norm_tsum_le_tsum_norm htail.1
    _ ≤ M * Real.exp (-κ * Real.sqrt ((s / 2) *
        (3 * vacuumTreeSystole T / (4 * Real.sqrt 2)))) := htail.2

/-- At the root slot, the white receiver's twisted periodization differs from its zero-period
plane value by the weighted nonzero-image tail of `ρ ⋆ c`. -/
theorem uvSection_memberWhiteRootImage_error_le
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {κ s Cint Cgram : ℝ}
    (Gc : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    {ε : ConditionalRGDegreeParameter} {b ρ δ Cg Ci' Cg' Cp' : ℝ}
    (hCaps : VacuumPlanarMemberScaleCaps ε s b ρ δ Cint Cg Ci' Cg' Cp')
    (hCi' : 0 ≤ Ci') (hscale : (sourceFastSetup S.family S.member).s0.val = s)
    (hy : ‖(sourceFastSetup S.family S.member).y‖ ≤ s)
    (f : Fin 2) (q : Pt)
    (hq : momentumNorm (rgIntegerDisplacement q) ≤ vacuumTreeSystole T / 4) :
    ‖(∑' γ : Γ[T], G.flavorTwist O f (q + γ.val) *
        uvKernelConv
          (uvKernelRes (fun z => -uvSectionReducedKernel
            (sourceFastSetup S.family S.member) O f z))
          (uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero) (q + γ.val)) -
      G.flavorTwist O f q * uvKernelConv
        (uvKernelRes (fun z => -uvSectionReducedKernel
          (sourceFastSetup S.family S.member) O f z))
        (uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero) q‖ ≤
      (2 * (Cint / s)) * Real.exp (-κ * Real.sqrt ((s / 2) *
        (3 * vacuumTreeSystole T / (4 * Real.sqrt 2)))) := by
  have hs : 0 ≤ s := by
    rw [← hscale]
    exact (sourceFastSetup S.family S.member).s0.property.le
  obtain ⟨hconv, hmass⟩ := uvSection_memberWhiteResolventConvolution_weighted_l1
    G S O Gc hCaps hCi' hscale hy f
  have hτ' := finiteVolumeBBFFlavorTwist_norm_eq_one O.shell.p (physicalTorusBoundary G)
    (fun z => by simp [physicalTorusBoundary, torusFirstStepOrientationCharacter_norm])
  have hτ : ∀ z, ‖G.flavorTwist O f z‖ = 1 := by
    intro z
    simpa [CoefficientRgSampledPhysicalGrid.flavorTwist, physicalTorusBoundary] using hτ' f z
  exact uvKernelCosetSum_rootImage_error_le T κ s (2 * (Cint / s))
    Gc.kappa_nonneg hs (G.flavorTwist O f)
    (uvKernelConv
      (uvKernelRes (fun z => -uvSectionReducedKernel
        (sourceFastSetup S.family S.member) O f z))
      (uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero))
    hτ hconv hmass q hq

/-- The selected member's corrected-shell reserve gives the root-slot image tail for its twisted
plane resolvent. -/
theorem uvSection_memberTwistedResolvent_nonzeroImage_mass_le
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {ε : ConditionalRGDegreeParameter} {κ s b ρ δ Cint Cg Ci' Cg' Cp' : ℝ}
    (Gc : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cg)
    (hCaps : VacuumPlanarMemberScaleCaps ε s b ρ δ Cint Cg Ci' Cg' Cp')
    (hCi' : 0 ≤ Ci')
    (hscale : (sourceFastSetup S.family S.member).s0.val = s)
    (hy : ‖(sourceFastSetup S.family S.member).y‖ ≤ s) (f : Fin 2)
    (q : Pt) (hq : momentumNorm (rgIntegerDisplacement q) ≤ vacuumTreeSystole T / 4) :
    Summable (fun γ : {γ : Γ[T] // γ ≠ 0} =>
      ‖G.flavorTwist O f (q + γ.val) *
        uvKernelRes (fun z => -uvSectionReducedKernel (sourceFastSetup S.family S.member) O f z)
          (q + γ.val)‖) ∧
      ∑' γ : {γ : Γ[T] // γ ≠ 0},
        ‖G.flavorTwist O f (q + γ.val) *
          uvKernelRes (fun z => -uvSectionReducedKernel (sourceFastSetup S.family S.member) O f z)
            (q + γ.val)‖ ≤
        2 * Real.exp (-κ * Real.sqrt ((s / 2) *
          (3 * vacuumTreeSystole T / (4 * Real.sqrt 2)))) := by
  have hκ : 0 ≤ κ := Gc.kappa_nonneg
  have hs : 0 ≤ s := by
    rw [← hscale]
    exact (sourceFastSetup S.family S.member).s0.property.le
  obtain ⟨hρ, hρmass⟩ := uvSectionResolvent_weighted_l1_of_memberScaleCaps
    (sourceFastSetup S.family S.member) O Gc hCaps hCi' hscale hy f
  have hτ' :=
    finiteVolumeBBFFlavorTwist_norm_eq_one O.shell.p (physicalTorusBoundary G)
      (fun z => by simp [physicalTorusBoundary, torusFirstStepOrientationCharacter_norm])
  have hτ : ∀ z, ‖G.flavorTwist O f z‖ = 1 := by
    intro z
    simpa [CoefficientRgSampledPhysicalGrid.flavorTwist, physicalTorusBoundary] using hτ' f z
  exact uvSection_twistedResolvent_nonzeroImage_mass_le T κ s 2 hκ hs
    (G.flavorTwist O f)
    (uvKernelRes (fun z => -uvSectionReducedKernel (sourceFastSetup S.family S.member) O f z))
    hτ hρ hρmass q hq

/-- The selected member's black torus receiver differs from its zero-period plane entry by the
root-slot nonzero-image mark. -/
theorem uvSection_memberRootImage_error_le
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {ε : ConditionalRGDegreeParameter} {κ s b ρ δ Cint Cg Ci' Cg' Cp' : ℝ}
    (Gc : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cg)
    (hCaps : VacuumPlanarMemberScaleCaps ε s b ρ δ Cint Cg Ci' Cg' Cp')
    (hCi' : 0 ≤ Ci')
    (hscale : (sourceFastSetup S.family S.member).s0.val = s)
    (hy : ‖(sourceFastSetup S.family S.member).y‖ ≤ s)
    (f : Fin 2) (q : Pt)
    (hq : momentumNorm (rgIntegerDisplacement q) ≤ vacuumTreeSystole T / 4) :
    ‖(∑' γ : Γ[T], G.flavorTwist O f (q + γ.val) *
        uvKernelRes (fun z => -uvSectionReducedKernel
          (sourceFastSetup S.family S.member) O f z) (q + γ.val)) -
      G.flavorTwist O f q * uvKernelRes (fun z => -uvSectionReducedKernel
        (sourceFastSetup S.family S.member) O f z) q‖ ≤
      2 * Real.exp (-κ * Real.sqrt ((s / 2) *
        (3 * vacuumTreeSystole T / (4 * Real.sqrt 2)))) := by
  have hs : 0 ≤ s := by
    rw [← hscale]
    exact (sourceFastSetup S.family S.member).s0.property.le
  obtain ⟨hρ, hρmass⟩ := uvSectionResolvent_weighted_l1_of_memberScaleCaps
    (sourceFastSetup S.family S.member) O Gc hCaps hCi' hscale hy f
  have hτ' := finiteVolumeBBFFlavorTwist_norm_eq_one O.shell.p (physicalTorusBoundary G)
    (fun z => by simp [physicalTorusBoundary, torusFirstStepOrientationCharacter_norm])
  have hτ : ∀ z, ‖G.flavorTwist O f z‖ = 1 := by
    intro z
    simpa [CoefficientRgSampledPhysicalGrid.flavorTwist, physicalTorusBoundary] using hτ' f z
  exact uvKernelCosetSum_rootImage_error_le T κ s 2 Gc.kappa_nonneg hs
    (G.flavorTwist O f)
    (uvKernelRes (fun z => -uvSectionReducedKernel (sourceFastSetup S.family S.member) O f z))
    hτ hρ hρmass q hq

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
