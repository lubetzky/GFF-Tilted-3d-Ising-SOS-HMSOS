-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionGenericWhite
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionTorusReceive
import Mathlib.Tactic

/-! # The white zero-jet receivers on the torus

The receiving map of a white emitter at the zero-jet slot `u` of the quotient section is the column at `u`
of `(1 + Jᵀ C)⁻¹` (`uvWhiteReceive_entries_generic`). At the white compensating slots `(f, a, x')` it is
`δ - coef f a · π(τ_f ⋆ (ρ_f ⋆ c_f))(x' - x)`, where `ρ_f` is the plane resolvent kernel of the reduced
kernel, `c_f` the plane zero-jet line, and `π` the coset sum over the period lattice. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51
open scoped Matrix

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- A torus pairing entry between two onsite jet slots of one flavour is the coset sum of the twisted
plane line. -/
theorem uvTorus_pairing_eq
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    (w : Fin 2) (b c : JetMultiIndex) (x y : Pt) :
    finiteVolumeBBFGridPairing Γ[T] (G.flavorTwist O)
        (fun a q => vacuumPlanarSectionDiagonal O 0 a q)
        (w, b, (x : Pt ⧸ Γ[T])) (w, c, (y : Pt ⧸ Γ[T])) =
      uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O w) (uvSectionPlaneLine O w b c))
        (QuotientAddGroup.mk (x - y)) := by
  rw [uvKernelCosetSum_mk]
  have h := physicalT3_uvPlaneCovariancePower_hasSum_gridImages G S O hR hC 0 w b c x y
  dsimp only at h
  simp only [pow_zero, mul_one] at h
  exact h.2.tsum_eq.symm

/-- The covariance entry between a black zero-jet slot and a white slot of one flavour on the torus
section. -/
theorem uvTorus_C_entry
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (f : Fin 2) (c : JetMultiIndex) (x y : Q[T]) :
    uvNativeSectionCovariance G O ix (ix.symm ((jetBlackLabel f, JetMultiIndex.zero), x))
        (ix.symm ((jetWhiteLabel f, c), y)) =
      uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O f)
        (uvSectionPlaneLine O f JetMultiIndex.zero c)) (x - y) := by
  have hBlack : infraredLabelFlavor (jetBlackLabel f) = f := by fin_cases f <;> decide
  have hWhite : infraredLabelFlavor (jetWhiteLabel f) = f := by fin_cases f <;> decide
  have hx : (QuotientAddGroup.mk x.out : Q[T]) = x := QuotientAddGroup.out_eq' x
  have hy : (QuotientAddGroup.mk y.out : Q[T]) = y := QuotientAddGroup.out_eq' y
  have hxy : (QuotientAddGroup.mk (x.out - y.out) : Q[T]) = x - y := by
    rw [QuotientAddGroup.mk_sub, hx, hy]
  rw [← hxy, ← uvTorus_pairing_eq G S O hR hC f JetMultiIndex.zero c x.out y.out,
    uvNativeSectionCovariance_apply]
  simp only [Equiv.apply_symm_apply, finiteVolumeBBFSiteLeg, hBlack, hWhite, hx, hy]

/-- The negated reduced kernel of each flavour is summable of mass at most `1/2`. -/
theorem uvReducedKernel_neg_l1 {P : PhysicalDispersionSetup} {O : AdaptedInfraredCutoffData}
    {R : ℝ} (hR : VacuumPlanarMemberInverseReserves P O R) (f : Fin 2) :
    Summable (fun z => ‖(-uvSectionReducedKernel P O f z : ℂ)‖) ∧
      ∑' z, ‖(-uvSectionReducedKernel P O f z : ℂ)‖ ≤ 1 / 2 := by
  obtain ⟨_, _, hs, hrow, -⟩ := hR 0 f
  simp only [norm_neg]
  exact ⟨hs, hrow⟩

/-- The white zero-jet rows of the torus receiving map: the column at a white zero-jet emitter of
`(1 + Jᵀ C)⁻¹` equals `δ` minus the compensating coefficient times the coset sum of the twisted
convolution of the plane resolvent kernel with the plane zero-jet line. -/
theorem uvTorus_whiteReceive
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) :
    let J := uvFieldNativeSectionCompensator (sourceFastSetup S.family S.member) ix
    let C := uvNativeSectionCovariance G O ix
    (∀ (g f : Fin 2) (a : Option (Fin 2)) (xe x' : Q[T]),
      (1 + J.transpose * C)⁻¹
        (ix.symm ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), x'))
        (ix.symm ((jetWhiteLabel g, JetMultiIndex.zero), xe)) =
      (if ix.symm ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), x') =
          ix.symm ((jetWhiteLabel g, JetMultiIndex.zero), xe) then 1 else 0) -
      (if f = g then lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) f a *
        uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O f)
          (uvKernelConv (uvKernelRes (fun z =>
            -uvSectionReducedKernel (sourceFastSetup S.family S.member) O f z))
            (uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero))) (x' - xe) else 0)) ∧
    (∀ (u v : Fin m),
      (∀ (x : Q[T]) (f : Fin 2) (a : Option (Fin 2)),
        v ≠ ix.symm ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), x)) →
      (1 + J.transpose * C)⁻¹ v u = if v = u then 1 else 0) := by
  intro J C
  have hBlack (f : Fin 2) : infraredLabelFlavor (jetBlackLabel f) = f := by fin_cases f <;> decide
  have hWhite (f : Fin 2) : infraredLabelFlavor (jetWhiteLabel f) = f := by fin_cases f <;> decide
  have hCross : ∀ (x y : Q[T]) (f g : Fin 2) (a : JetMultiIndex), f ≠ g →
      C (ix.symm ((jetBlackLabel f, JetMultiIndex.zero), x))
        (ix.symm ((jetWhiteLabel g, a), y)) = 0 := by
    intro x y f g a hfg
    simp only [C, uvNativeSectionCovariance_apply, Equiv.apply_symm_apply, finiteVolumeBBFSiteLeg,
      hBlack, hWhite, finiteVolumeBBFGridPairing, hfg, ite_false]
  have hDinv (f : Fin 2) := uvTorus_D_inv G S O hR hC ix f
  have hτ : ∀ a z, ‖G.flavorTwist O a z‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one O.shell.p (physicalTorusBoundary G)
      (fun z => by simp [physicalTorusBoundary, torusFirstStepOrientationCharacter_norm])
  obtain ⟨h1, h2⟩ := uvWhiteReceive_entries_generic
    (lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member)) ix C J rfl hCross
    (fun f => 1 + Matrix.of (fun x y : Q[T] =>
      ∑ a : Option (Fin 2), lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) f a *
        C (ix.symm ((jetBlackLabel f, JetMultiIndex.zero), x))
          (ix.symm ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), y))))
    (fun f => rfl) (fun f => (hDinv f).1)
  refine ⟨fun g f a xe x' => ?_, h2⟩
  rw [h1 _ x' f a]
  congr 1
  by_cases hfg : f = g
  · subst hfg
    simp only [ite_true]
    congr 1
    obtain ⟨hn, hb⟩ := uvReducedKernel_neg_l1 hR f
    obtain ⟨hρ, -⟩ := uvKernelRes_l1 hn hb (by norm_num : (1 / 2 : ℝ) < 1)
    have hc : Summable fun z => ‖uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero z‖ :=
      (uvSectionPlaneLine_l1_le hC f JetMultiIndex.zero JetMultiIndex.zero).1
    have htw {k : Pt → ℂ} (hk : Summable fun z => ‖k z‖) :
        Summable fun z => ‖uvKernelTwist (G.flavorTwist O f) k z‖ := by
      simpa only [uvKernelTwist, norm_mul, hτ, one_mul] using hk
    have hconv := uvKernelCosetSum_conv (Γ := Γ[T]) (htw hρ) (htw hc) (x' - xe)
    rw [uvKernelConv_twist] at hconv
    rw [hconv]
    refine (Fintype.sum_equiv (Equiv.subRight xe) _ _ fun y => ?_)
    simp only [Equiv.subRight_apply]
    have hCe : C (ix.symm ((jetBlackLabel f, JetMultiIndex.zero), y))
        (ix.symm ((jetWhiteLabel f, JetMultiIndex.zero), xe)) = uvKernelCosetSum Γ[T]
          (uvKernelTwist (G.flavorTwist O f) (uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero))
          (y - xe) := uvTorus_C_entry G S O hR hC ix f JetMultiIndex.zero y xe
    rw [(hDinv f).2, uvCirculant, Matrix.of_apply, hCe,
      show x' - xe - (y - xe) = x' - y by abel]
  · simp only [hfg, ite_false]
    rw [Finset.sum_eq_zero (fun y _ => by rw [hCross y xe f g JetMultiIndex.zero hfg, mul_zero]),
      mul_zero]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

