-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionGenericReceive
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionTorusKernel
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetAbsorbedWords
import Mathlib.Tactic

/-! # The black zero-jet receivers on the torus are the twisted periodization of the plane resolvent

On the quotient section `Q[T]` of the torus the receiving map of a black zero-jet emitter reads only
black zero-jet slots, with entries `(D_t f)⁻¹` where `D_t f = 1 - circ π(τ_f ⋆ (-red f))` is the
reduced denominator of flavour `f` (`uvSection_blackReceive_entries` of the plane, transported to the
torus by `uvBlackReceive_entries_generic`). By the Neumann series of the reduced kernel, `(D_t f)⁻¹` is
the circulant of the coset sum of the twisted plane resolvent kernel `τ_f · res (-red f)`. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51
open scoped Matrix

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- Right inverse form of `uvKernel_cosetSum_resolvent`. -/
theorem uvKernel_cosetSum_resolvent_mul {G : Type*} [AddCommGroup G] {Γ : AddSubgroup G}
    [Fintype (G ⧸ Γ)] {a : G → ℂ}
    (ha : Summable fun z => ‖a z‖) {r : ℝ} (hr : ∑' z, ‖a z‖ ≤ r) (hr1 : r < 1) :
    (1 - uvCirculant (uvKernelCosetSum Γ a)) * uvCirculant (uvKernelCosetSum Γ (uvKernelRes a)) = 1 := by
  have hρ := (uvKernelRes_l1 ha hr hr1).1
  have hc := (uvKernelConv_l1 ha hρ).1
  have hδ := (uvKernelDelta_l1 (G := G)).1
  have hq (q : G ⧸ Γ) : uvKernelCosetSum Γ (uvKernelRes a) q =
      (if q = 0 then 1 else 0) +
        ∑ y : G ⧸ Γ, uvKernelCosetSum Γ a (q - y) * uvKernelCosetSum Γ (uvKernelRes a) y := by
    have h1 : uvKernelRes a = fun z => uvKernelDelta z + uvKernelConv a (uvKernelRes a) z :=
      funext fun z => uvKernelRes_eq ha hr hr1 z
    conv_lhs => rw [h1]
    rw [uvKernelCosetSum_add hδ hc, uvKernelCosetSum_delta,
      uvKernelCosetSum_conv ha hρ]
  rw [sub_mul, one_mul, sub_eq_iff_eq_add', uvCirculant_mul, ← uvCirculant_delta]
  ext x y
  simp only [uvCirculant, Matrix.of_apply, Matrix.add_apply]
  rw [hq (x - y)]
  ring

/-- The reduced torus denominator of each flavour is invertible, with inverse the circulant of the
coset sum of the twisted plane resolvent kernel. -/
theorem uvTorus_D_inv
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (f : Fin 2) :
    let D : Matrix Q[T] Q[T] ℂ := 1 + Matrix.of (fun x y : Q[T] =>
      ∑ a : Option (Fin 2), lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) f a *
        uvNativeSectionCovariance G O ix (ix.symm ((jetBlackLabel f, JetMultiIndex.zero), x))
          (ix.symm ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), y)))
    D.det ≠ 0 ∧ D⁻¹ = uvCirculant (uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O f)
      (uvKernelRes (fun z => -uvSectionReducedKernel (sourceFastSetup S.family S.member) O f z)))) := by
  intro D
  have hτ : ∀ a z, ‖G.flavorTwist O a z‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one O.shell.p (physicalTorusBoundary G)
      (fun z => by simp [physicalTorusBoundary, torusFirstStepOrientationCharacter_norm])
  obtain ⟨_, _, hs, hrow, -⟩ := hR 0 f
  have hnorm (z : Pt) : ‖uvKernelTwist (G.flavorTwist O f)
      (fun z => -uvSectionReducedKernel (sourceFastSetup S.family S.member) O f z) z‖ =
      ‖uvSectionReducedKernel (sourceFastSetup S.family S.member) O f z‖ := by
    simp only [uvKernelTwist, norm_mul, hτ, one_mul, norm_neg]
  have hsum : Summable fun z => ‖uvKernelTwist (G.flavorTwist O f)
      (fun z => -uvSectionReducedKernel (sourceFastSetup S.family S.member) O f z) z‖ := by
    simp_rw [hnorm]
    exact hs
  have hbd : ∑' z, ‖uvKernelTwist (G.flavorTwist O f)
      (fun z => -uvSectionReducedKernel (sourceFastSetup S.family S.member) O f z) z‖ ≤ 1 / 2 := by
    simp_rw [hnorm]
    exact hrow
  have hD : D = 1 - uvCirculant (uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O f)
      (fun z => -uvSectionReducedKernel (sourceFastSetup S.family S.member) O f z))) :=
    uvTorus_D_eq G S O hR hC ix f
  have hmul := uvKernel_cosetSum_resolvent_mul (Γ := Γ[T]) hsum hbd (by norm_num)
  have hinv := uvKernel_cosetSum_resolvent (Γ := Γ[T]) hsum hbd (by norm_num)
  rw [uvKernelRes_twist] at hmul hinv
  rw [← hD] at hmul hinv
  exact ⟨isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse hmul), hinv⟩

/-- The black zero-jet rows of the torus receiving resolvent `(1 + C Jᵀ)⁻¹` of the native section:
on the black zero-jet columns the entry is the coset sum of the twisted plane resolvent kernel of the
reduced kernel (zero across flavours), and every other column vanishes. -/
theorem uvTorus_blackReceive
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) :
    let J := uvFieldNativeSectionCompensator (sourceFastSetup S.family S.member) ix
    let C := uvNativeSectionCovariance G O ix
    (∀ (f g : Fin 2) (x y : Q[T]),
      (1 + C * J.transpose)⁻¹ (ix.symm ((jetBlackLabel f, JetMultiIndex.zero), x))
        (ix.symm ((jetBlackLabel g, JetMultiIndex.zero), y)) =
      if f = g then uvKernelCosetSum Γ[T] (uvKernelTwist (G.flavorTwist O g)
        (uvKernelRes (fun z => -uvSectionReducedKernel (sourceFastSetup S.family S.member) O g z)))
        (x - y) else 0) ∧
    (∀ (f : Fin 2) (x : Q[T]) (u : Fin m),
      (∀ (g : Fin 2) (y : Q[T]), u ≠ ix.symm ((jetBlackLabel g, JetMultiIndex.zero), y)) →
      (1 + C * J.transpose)⁻¹ (ix.symm ((jetBlackLabel f, JetMultiIndex.zero), x)) u = 0) := by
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
  obtain ⟨h1, h2⟩ := uvBlackReceive_entries_generic
    (lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member)) ix C J rfl hCross
    (fun f => 1 + Matrix.of (fun x y : Q[T] =>
      ∑ a : Option (Fin 2), lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) f a *
        C (ix.symm ((jetBlackLabel f, JetMultiIndex.zero), x))
          (ix.symm ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), y))))
    (fun f => rfl) (fun f => (hDinv f).1)
  refine ⟨fun f g x y => ?_, fun f x u hu => h2 (x, f) u fun y => hu y.2 y.1⟩
  rw [h1 (x, f) (y, g)]
  by_cases hfg : f = g
  · subst hfg
    simp only [ite_true]
    rw [(hDinv f).2]
    rfl
  · simp [hfg]

/-- The same on representatives: the diagonal-flavour black zero-jet entry at the classes of `x` and
`y` is the image sum over the period lattice of the twisted plane resolvent kernel. -/
theorem uvTorus_blackReceive_mk
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (f : Fin 2) (x y : Pt) :
    (1 + uvNativeSectionCovariance G O ix *
        (uvFieldNativeSectionCompensator (sourceFastSetup S.family S.member) ix).transpose)⁻¹
      (ix.symm ((jetBlackLabel f, JetMultiIndex.zero), (x : Q[T])))
      (ix.symm ((jetBlackLabel f, JetMultiIndex.zero), (y : Q[T]))) =
    ∑' γ : Γ[T], G.flavorTwist O f (x - y + γ.val) *
      uvKernelRes (fun z => -uvSectionReducedKernel (sourceFastSetup S.family S.member) O f z)
        (x - y + γ.val) := by
  rw [(uvTorus_blackReceive G S O hR hC ix).1 f f]
  simp only [↓reduceIte]
  rw [← QuotientAddGroup.mk_sub, uvKernelCosetSum_mk]
  rfl

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

