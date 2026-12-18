-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedReceiverProfileActual
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedPinnedLegMass
import Mathlib.Tactic

/-! # Uniform weighted mass of the selected-member receiver columns -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51
open scoped Matrix ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The actual receiver profile has bounded weighted column mass on a selected member. Black
columns are the weighted resolvent columns. White columns split into their identity contribution
and the weighted resolvent-line convolution. -/
theorem uvPinnedReceiverProfile_le_of_memberCaps
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    {ε : ConditionalRGDegreeParameter} {b ρ δ Cg Ci' Cg' Cp' : ℝ}
    (hCaps : VacuumPlanarMemberScaleCaps ε s b ρ δ Cint Cg Ci' Cg' Cp')
    (hCi' : 0 ≤ Ci') (hscale : (sourceFastSetup S.family S.member).s0.val = s)
    (hy : ‖(sourceFastSetup S.family S.member).y‖ ≤ s)
    {a : ℝ} (ha : 0 ≤ a) (hcolumnRate : a * Real.sqrt (Real.sqrt 2) ≤ κ)
    (hs : 0 < s) (hs1 : s ≤ 1) (hCint : 0 ≤ Cint)
    {R : ℝ} (hR : VacuumPlanarMemberInverseReserves
      (sourceFastSetup S.family S.member) O R)
    (α : JetLeg) :
    uvPinnedReceiverProfile G ix (uvNativeSectionCovariance G O ix)
      (uvFieldNativeSectionCompensator (sourceFastSetup S.family S.member) ix)
      0 a (s / 2) 1 α ≤ Real.exp a * (10 + 12 * Cint) := by
  classical
  let P := sourceFastSetup S.family S.member
  let C := uvNativeSectionCovariance G O ix
  let J := uvFieldNativeSectionCompensator P ix
  let e := torusFirstStepModeQuotientEquiv T
  let W (x : X[T]) := uvSectionOwnerProfileWeight T 0 a (s / 2) 1 x
  have hτ (f : Fin 2) (z : ℤ × ℤ) : ‖G.flavorTwist O f z‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one O.shell.p (physicalTorusBoundary G)
      (fun z => by simp [physicalTorusBoundary, torusFirstStepOrientationCharacter_norm]) f z
  have hres (f : Fin 2) :
      Summable (fun z : ℤ × ℤ => jetKernelOneStepLineWeight κ (s / 2) z *
        ‖uvKernelRes (fun z => -uvSectionReducedKernel P O f z) z‖) ∧
      (∑' z : ℤ × ℤ, jetKernelOneStepLineWeight κ (s / 2) z *
        ‖uvKernelRes (fun z => -uvSectionReducedKernel P O f z) z‖) ≤ 2 :=
    uvSectionResolvent_weighted_l1_of_memberScaleCaps P O hC hCaps hCi' hscale hy f
  have hconv (f : Fin 2) :
      Summable (fun z : ℤ × ℤ => jetKernelOneStepLineWeight κ (s / 2) z *
        ‖uvKernelConv (uvKernelRes (fun z => -uvSectionReducedKernel P O f z))
          (uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero) z‖) ∧
      (∑' z : ℤ × ℤ, jetKernelOneStepLineWeight κ (s / 2) z *
        ‖uvKernelConv (uvKernelRes (fun z => -uvSectionReducedKernel P O f z))
          (uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero) z‖) ≤
        2 * (Cint / s) :=
    uvSection_memberWhiteResolventConvolution_weighted_l1 G S O hC hCaps hCi' hscale hy f
  have hcoeff (f : Fin 2) :
      ‖lastMode_compensatingJetCoefficient P f none‖ ≤ s * s ∧
      ‖lastMode_compensatingJetCoefficient P f (some 0)‖ ≤ s ∧
      ‖lastMode_compensatingJetCoefficient P f (some 1)‖ ≤ s := by
    have hpar : ‖P.y‖ ≤ P.s0.val := by rw [hscale]; exact hy
    have hn : ‖P.y.1‖ ≤ P.s0.val ∧ ‖P.y.2.1‖ ≤ P.s0.val ∧
        ‖P.y.2.2‖ ≤ P.s0.val := by
      simpa only [Prod.norm_def, max_le_iff] using hpar
    have hnone : ‖lastMode_compensatingJetCoefficient P f none‖ ≤ P.s0.val * P.s0.val := by
      have hh := mul_le_mul_of_nonneg_left hn.1 P.s0.property.le
      fin_cases f <;> simpa [lastMode_compensatingJetCoefficient, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg P.s0.property.le] using hh
    have hzero : ‖lastMode_compensatingJetCoefficient P f (some 0)‖ ≤ P.s0.val := by
      fin_cases f <;> simpa [lastMode_compensatingJetCoefficient, norm_mul] using hn.2.1
    have hunit : ‖lastMode_compensatingJetCoefficient P f (some 1)‖ ≤ P.s0.val := by
      fin_cases f <;> simpa [lastMode_compensatingJetCoefficient, norm_mul] using hn.2.2
    exact ⟨by simpa only [← hscale] using hnone, by simpa only [← hscale] using hzero,
      by simpa only [← hscale] using hunit⟩
  have hcoeffSum (f : Fin 2) :
      (∑ q : Option (Fin 2), ‖lastMode_compensatingJetCoefficient P f q‖) ≤ s * s + 2 * s := by
    rw [Fintype.sum_option, Fin.sum_univ_two]
    nlinarith [hcoeff f |>.1, hcoeff f |>.2.1, hcoeff f |>.2.2]
  have hWnonneg (x : X[T]) : 0 ≤ W x := Real.exp_nonneg _
  have hdist0 : uvSectionOwnerDist T 0 (0 : X[T]) = 0 := by
    rw [uvSectionOwnerDist_eq_infraredTorusDistance]
    exact le_antisymm
      (by
        simpa [momentumNorm] using
          infraredTorusDistance_le_lift Γ[T] (0 : ℤ × ℤ))
      (infraredTorusDistance_nonneg Γ[T] 0)
  have hWzero : W 0 ≤ Real.exp a := by
    have hs2 : 0 ≤ s / 2 := by positivity
    have hroot : Real.sqrt (s / 2) ≤ 1 := by
      nlinarith [Real.sq_sqrt hs2, Real.sqrt_nonneg (s / 2), hs1]
    have hweight : W 0 = Real.exp (a * Real.sqrt (s / 2)) := by
      simp [W, uvSectionOwnerProfileWeight, hdist0]
    rw [hweight]
    calc
      Real.exp (a * Real.sqrt (s / 2)) ≤ Real.exp (a * 1) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hroot ha)
      _ = Real.exp a := by ring_nf
  have hblackEach (w : Fin 2) :
      (∑ x : X[T], W x * ‖uvFieldNativeSection_receive ix C J
        ((jetBlackLabel w, JetMultiIndex.zero), e x) (α, 0)‖) ≤ W 0 * 4 := by
    calc
      _ ≤ ∑ x : X[T], W x * ∑ f : Fin 2,
          ‖uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O f)
            (uvKernelRes (fun z => -uvSectionReducedKernel P O f z))) (e x)‖ := by
        apply Finset.sum_le_sum
        intro x hx
        exact mul_le_mul_of_nonneg_left
          (uvBlackReceive_entry_le_kernelSum G S O hR hC ix w (e x) α)
          (hWnonneg x)
      _ = ∑ f : Fin 2, ∑ x : X[T], W x *
          ‖uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O f)
            (uvKernelRes (fun z => -uvSectionReducedKernel P O f z))) (e x)‖ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
      _ ≤ ∑ f : Fin 2, W 0 * 2 := by
        apply Finset.sum_le_sum
        intro f hf
        exact @uvSectionOwnerProfile_blackCosetColumn_le T 0 a (s / 2) 1 κ 2
          ha (by positivity) (by norm_num) hcolumnRate (G.flavorTwist O f) (hτ f)
          (fun _ z => uvKernelRes (fun z => -uvSectionReducedKernel P O f z) z)
          (fun _ => (hres f).1) (fun _ => (hres f).2) 0
      _ = W 0 * 4 := by simp; ring
  have hwhiteEach (w : Fin 2) :
      (∑ x : X[T], W x * ‖uvFieldNativeSection_receive ix C J
        ((jetWhiteLabel w, JetMultiIndex.zero), e x) (α, 0)‖) ≤
      W 0 * (1 + 2 * Cint * (s + 2)) := by
    have hconvCol :
        (∑ x : X[T], W x * ‖uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O w)
          (uvKernelConv (uvKernelRes (fun z => -uvSectionReducedKernel P O w z))
            (uvSectionPlaneLine O w JetMultiIndex.zero JetMultiIndex.zero))) (-e x)‖) ≤
        W 0 * (2 * (Cint / s)) :=
      @uvSectionOwnerProfile_negCosetColumn_le T 0 a (s / 2) 1 κ (2 * (Cint / s))
        ha (by positivity) (by norm_num) hcolumnRate (G.flavorTwist O w) (hτ w)
        (fun z => uvKernelConv (uvKernelRes (fun z => -uvSectionReducedKernel P O w z))
          (uvSectionPlaneLine O w JetMultiIndex.zero JetMultiIndex.zero) z)
        ((hconv w).1) ((hconv w).2)
    have hconvSum :
        (∑ x : X[T], W x * ∑ q : Option (Fin 2),
          ‖lastMode_compensatingJetCoefficient P w q‖ *
            ‖uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O w)
              (uvKernelConv (uvKernelRes (fun z => -uvSectionReducedKernel P O w z))
                (uvSectionPlaneLine O w JetMultiIndex.zero JetMultiIndex.zero))) (-e x)‖) ≤
        W 0 * (2 * (Cint / s)) * (s * s + 2 * s) := by
      calc
        _ = ∑ q : Option (Fin 2), ‖lastMode_compensatingJetCoefficient P w q‖ *
            (∑ x : X[T], W x *
              ‖uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O w)
                (uvKernelConv (uvKernelRes (fun z => -uvSectionReducedKernel P O w z))
                  (uvSectionPlaneLine O w JetMultiIndex.zero JetMultiIndex.zero))) (-e x)‖) := by
          calc
            _ = ∑ x : X[T], ∑ q : Option (Fin 2), W x *
                (‖lastMode_compensatingJetCoefficient P w q‖ *
                  ‖uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O w)
                    (uvKernelConv (uvKernelRes (fun z => -uvSectionReducedKernel P O w z))
                      (uvSectionPlaneLine O w JetMultiIndex.zero JetMultiIndex.zero))) (-e x)‖) := by
                  apply Finset.sum_congr rfl
                  intro x hx
                  rw [Finset.mul_sum]
            _ = ∑ q : Option (Fin 2), ∑ x : X[T], W x *
                (‖lastMode_compensatingJetCoefficient P w q‖ *
                  ‖uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O w)
                    (uvKernelConv (uvKernelRes (fun z => -uvSectionReducedKernel P O w z))
                      (uvSectionPlaneLine O w JetMultiIndex.zero JetMultiIndex.zero))) (-e x)‖) :=
                  Finset.sum_comm
            _ = ∑ q : Option (Fin 2), ‖lastMode_compensatingJetCoefficient P w q‖ *
                (∑ x : X[T], W x *
                  ‖uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O w)
                    (uvKernelConv (uvKernelRes (fun z => -uvSectionReducedKernel P O w z))
                      (uvSectionPlaneLine O w JetMultiIndex.zero JetMultiIndex.zero))) (-e x)‖) := by
                  apply Finset.sum_congr rfl
                  intro q hq
                  calc
                    _ = ∑ x : X[T], (W x *
                        ‖uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O w)
                          (uvKernelConv (uvKernelRes (fun z => -uvSectionReducedKernel P O w z))
                            (uvSectionPlaneLine O w JetMultiIndex.zero JetMultiIndex.zero))) (-e x)‖) *
                        ‖lastMode_compensatingJetCoefficient P w q‖ := by
                          apply Finset.sum_congr rfl
                          intro x hx
                          ring
                    _ = (∑ x : X[T], W x *
                        ‖uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O w)
                          (uvKernelConv (uvKernelRes (fun z => -uvSectionReducedKernel P O w z))
                            (uvSectionPlaneLine O w JetMultiIndex.zero JetMultiIndex.zero))) (-e x)‖) *
                        ‖lastMode_compensatingJetCoefficient P w q‖ := by rw [Finset.sum_mul]
                    _ = ‖lastMode_compensatingJetCoefficient P w q‖ * _ := by ring
        _ ≤ ∑ q : Option (Fin 2), ‖lastMode_compensatingJetCoefficient P w q‖ *
            (W 0 * (2 * (Cint / s))) := by
          apply Finset.sum_le_sum
          intro q hq
          exact mul_le_mul_of_nonneg_left hconvCol
            (norm_nonneg (lastMode_compensatingJetCoefficient P w q))
        _ = W 0 * (2 * (Cint / s)) *
            (∑ q : Option (Fin 2), ‖lastMode_compensatingJetCoefficient P w q‖) := by
          calc
            _ = (∑ q : Option (Fin 2), ‖lastMode_compensatingJetCoefficient P w q‖) *
                (W 0 * (2 * (Cint / s)) ) := by rw [← Finset.sum_mul]
            _ = _ := by ring
        _ ≤ W 0 * (2 * (Cint / s)) * (s * s + 2 * s) := by
          exact mul_le_mul_of_nonneg_left (hcoeffSum w)
            (mul_nonneg (Real.exp_nonneg _) (by positivity))
    have hdeltaSum :
        (∑ x : X[T], W x * (if x = 0 then (1 : ℝ) else 0)) = W 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro x hx hne
        simp [hne]
      · intro hnot
        exact (hnot (Finset.mem_univ 0)).elim
    have hsimplify : W 0 * (2 * (Cint / s)) * (s * s + 2 * s) =
        W 0 * (2 * Cint * (s + 2)) := by
      field_simp [ne_of_gt hs] <;> ring
    calc
      _ ≤ ∑ x : X[T], W x * ((if x = 0 then (1 : ℝ) else 0) +
          ∑ q : Option (Fin 2), ‖lastMode_compensatingJetCoefficient P w q‖ *
            ‖uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O w)
              (uvKernelConv (uvKernelRes (fun z => -uvSectionReducedKernel P O w z))
                (uvSectionPlaneLine O w JetMultiIndex.zero JetMultiIndex.zero))) (-e x)‖) := by
        apply Finset.sum_le_sum
        intro x hx
        exact mul_le_mul_of_nonneg_left
          (uvWhiteReceive_entry_le_coeffConvSum G S O hR hC ix w x α)
          (hWnonneg x)
      _ = W 0 + (∑ x : X[T], W x * ∑ q : Option (Fin 2),
          ‖lastMode_compensatingJetCoefficient P w q‖ *
            ‖uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O w)
              (uvKernelConv (uvKernelRes (fun z => -uvSectionReducedKernel P O w z))
                (uvSectionPlaneLine O w JetMultiIndex.zero JetMultiIndex.zero))) (-e x)‖) := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, hdeltaSum]
      _ ≤ W 0 + W 0 * (2 * (Cint / s)) * (s * s + 2 * s) := add_le_add le_rfl hconvSum
      _ = W 0 * (1 + 2 * Cint * (s + 2)) := by rw [hsimplify]; ring
  have hblack :
      (∑ x : X[T], W x * ∑ w : Fin 2, ‖uvFieldNativeSection_receive ix C J
        ((jetBlackLabel w, JetMultiIndex.zero), e x) (α, 0)‖) ≤ W 0 * 8 := by
    calc
      _ = ∑ w : Fin 2, ∑ x : X[T], W x * ‖uvFieldNativeSection_receive ix C J
          ((jetBlackLabel w, JetMultiIndex.zero), e x) (α, 0)‖ := by
        calc
          _ = ∑ x : X[T], ∑ w : Fin 2, W x *
              ‖uvFieldNativeSection_receive ix C J
                ((jetBlackLabel w, JetMultiIndex.zero), e x) (α, 0)‖ := by
                apply Finset.sum_congr rfl
                intro x hx
                rw [Finset.mul_sum]
          _ = ∑ w : Fin 2, ∑ x : X[T], W x * ‖uvFieldNativeSection_receive ix C J
                ((jetBlackLabel w, JetMultiIndex.zero), e x) (α, 0)‖ := Finset.sum_comm
      _ ≤ ∑ w : Fin 2, W 0 * 4 := Finset.sum_le_sum fun w hw => hblackEach w
      _ = W 0 * 8 := by simp; ring
  have hwhite :
      (∑ x : X[T], W x * ∑ w : Fin 2, ‖uvFieldNativeSection_receive ix C J
        ((jetWhiteLabel w, JetMultiIndex.zero), e x) (α, 0)‖) ≤
      W 0 * (2 + 12 * Cint) := by
    calc
      _ = ∑ w : Fin 2, ∑ x : X[T], W x * ‖uvFieldNativeSection_receive ix C J
          ((jetWhiteLabel w, JetMultiIndex.zero), e x) (α, 0)‖ := by
        calc
          _ = ∑ x : X[T], ∑ w : Fin 2, W x *
              ‖uvFieldNativeSection_receive ix C J
                ((jetWhiteLabel w, JetMultiIndex.zero), e x) (α, 0)‖ := by
                apply Finset.sum_congr rfl
                intro x hx
                rw [Finset.mul_sum]
          _ = ∑ w : Fin 2, ∑ x : X[T], W x * ‖uvFieldNativeSection_receive ix C J
                ((jetWhiteLabel w, JetMultiIndex.zero), e x) (α, 0)‖ := Finset.sum_comm
      _ ≤ ∑ w : Fin 2, W 0 * (1 + 2 * Cint * (s + 2)) :=
        Finset.sum_le_sum fun w hw => hwhiteEach w
      _ ≤ W 0 * (2 + 12 * Cint) := by
        have hsFactor : 1 + 2 * Cint * (s + 2) ≤ 1 + 6 * Cint := by nlinarith
        calc
          _ = W 0 * (2 * (1 + 2 * Cint * (s + 2))) := by simp; ring
          _ ≤ W 0 * (2 * (1 + 6 * Cint)) :=
            mul_le_mul_of_nonneg_left (by nlinarith [hsFactor]) (Real.exp_nonneg _)
          _ = W 0 * (2 + 12 * Cint) := by ring
  have hprofileEq :
      uvPinnedReceiverProfile G ix C J 0 a (s / 2) 1 α =
        (∑ x : X[T], W x * ∑ w : Fin 2,
          ‖uvFieldNativeSection_receive ix C J
            ((jetWhiteLabel w, JetMultiIndex.zero), e x) (α, 0)‖) +
        (∑ x : X[T], W x * ∑ w : Fin 2,
          ‖uvFieldNativeSection_receive ix C J
            ((jetBlackLabel w, JetMultiIndex.zero), e x) (α, 0)‖) := by
    rw [uvPinnedReceiverProfile_eq_sum_siteColor]
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
    dsimp [W, e]
    rw [Finset.sum_add_distrib]
  calc
    _ = (∑ x : X[T], W x * ∑ w : Fin 2,
          ‖uvFieldNativeSection_receive ix C J
            ((jetWhiteLabel w, JetMultiIndex.zero), e x) (α, 0)‖) +
        (∑ x : X[T], W x * ∑ w : Fin 2,
          ‖uvFieldNativeSection_receive ix C J
            ((jetBlackLabel w, JetMultiIndex.zero), e x) (α, 0)‖) := hprofileEq
    _ ≤ W 0 * (2 + 12 * Cint) + W 0 * 8 := add_le_add hwhite hblack
    _ = W 0 * (10 + 12 * Cint) := by ring
    _ ≤ Real.exp a * (10 + 12 * Cint) :=
      mul_le_mul_of_nonneg_right hWzero (by positivity)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

