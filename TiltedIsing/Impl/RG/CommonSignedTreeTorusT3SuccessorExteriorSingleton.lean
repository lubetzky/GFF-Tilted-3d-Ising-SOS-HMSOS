-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorQuotientExterior
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSiteReadout
import Mathlib.Tactic

/-! # The prescribed singleton in the charged quotient site basis -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The unalternated kernel of the prescribed singleton uses its absolute
anchor, no derivatives and one black slot followed by one white slot.
Alternation acts on both the labels and their positions. -/
theorem sourceLocal_eq_alternating_sited (e : CoefficientRgEdge)
    (L : Fin 2 → Fin 2 → ℂ) (α : Fin 2 → JetLeg) (x : Fin 2 → ℤ × ℤ) :
    sourceLocal e L 2 α x =
      jetKernelOneStepAlternating (fun (a : Fin 2 → JetLeg) (t : Fin 2 → ℤ × ℤ) =>
        if (a 0).1.val % 2 = 0 ∧ (a 1).1.val % 2 = 1 ∧
          Prod.snd ∘ a = (fun _ => JetMultiIndex.zero) ∧ (∀ i, t i = anchor e) then
          2 * L (infraredLabelFlavor (a 0).1) (infraredLabelFlavor (a 1).1) else 0) α x := by
  unfold sourceLocal liftBilinear
  simp only [sourceRGRawSector, dite_true, sourceBilinearAlternating,
    jetKernelOneStepAlternating]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  have hsite : (fun i => x (π i) - anchor e) = 0 ↔ ∀ i, (x ∘ π) i = anchor e := by
    simp only [Function.comp_apply, funext_iff, Pi.zero_apply, sub_eq_zero]
  simp only [Function.comp_def, hsite]

/-- The gauge for an absolute lattice site retains the phase of that
specific lift. The charge determines whether the flavor twist occurs
in the numerator or denominator. -/
@[expose] noncomputable def absoluteSitePhase (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (α : Fin 4) (x : ℤ × ℤ) : ℂ :=
  if α.val % 2 = 0 then (τ (infraredLabelFlavor α) x)⁻¹ else τ (infraredLabelFlavor α) x

/-- The Fourier test at a prescribed absolute source site is its
charged quotient character times the full shifted-lift phase. This
applies to either flavor and either charge, including on a seam. -/
theorem chargedAbsoluteSite_eq_quotient {T : RGTorusShape}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ v x, ‖τ v x‖ = 1)
    (α : Fin 4) (χ : AddChar Q[T] ℂ) (x : ℤ × ℤ) :
    let q := finiteVolumeBBFGridMomentum Γ[T] τ (infraredLabelFlavor α, χ)
    finiteVolumeJetChargeCharacter α q x =
      absoluteSitePhase τ α x * finiteVolumeBBFCharge α χ (QuotientAddGroup.mk x) := by
  intro q
  have hw := infraredShiftedCharacter_planeWave Γ[T] (τ (infraredLabelFlavor α)) (hτ _) χ x
  change Complex.exp (Complex.I * (momentumPairing q (x.1, x.2) : ℂ)) =
    (τ (infraredLabelFlavor α) x)⁻¹ * χ (QuotientAddGroup.mk x) at hw
  change Complex.exp (Complex.I * ((jetLabelSign α * momentumPairing q (x.1, x.2) : ℝ) : ℂ)) = _
  by_cases h : α.val % 2 = 0
  · simpa only [jetLabelSign, absoluteSitePhase, finiteVolumeBBFCharge, h, ite_true, one_mul] using hw
  · simp only [jetLabelSign, absoluteSitePhase, finiteVolumeBBFCharge, h, ite_false, neg_mul,
      one_mul, Complex.ofReal_neg, mul_neg, Complex.exp_neg, hw, mul_inv_rev, inv_inv, AddChar.inv_apply']
    exact mul_comm _ _

/-- A prescribed singleton in incoming field units keeps its absolute
anchor phase on each leg. The retained projector applies to the word
without an extra field conversion of the prescribed matrix entry. -/
theorem prescribedSingleton_projectedWord {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (e : CoefficientRgEdge) (k : ℕ) (i j : Fin 2) (l : Fin 2 → Fin 2 → ℂ) :
    let α : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel j]
    let x := anchor e
    let τ := G.flavorTwist (physicalNativeShellChart A)
    let q (b : Fin 2) (χ : AddChar Q[T] ℂ) :=
      finiteVolumeBBFGridMomentum Γ[T] τ (infraredLabelFlavor (α b), χ)
    let ψ := finiteVolumeBBFGridField Γ[T] G.grid
    let P := G.projection (physicalNativeShellChart A) k
    l i j • ExteriorAlgebra.ιMulti ℂ 2 (fun b =>
      P (∑ χ : AddChar Q[T] ℂ, (jetLegMultiplier (α b) JetMultiIndex.zero (q b χ) *
        finiteVolumeJetChargeCharacter (α b) (q b χ) x) • ψ (α b) χ)) =
    (l i j * ∏ b, absoluteSitePhase τ (α b) x) •
      ExteriorAlgebra.ιMulti ℂ 2 (fun b =>
        P (physicalT3SiteGenerator G A ((α b, JetMultiIndex.zero), QuotientAddGroup.mk x))) := by
  intro α x τ q ψ P
  have hτ (ω : Fin 2) (y : ℤ × ℤ) : ‖τ ω y‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one (physicalNativeShellChart A).shell.p (physicalTorusBoundary G)
      (fun z => by simp [physicalTorusBoundary, torusFirstStepOrientationCharacter_norm]) ω y
  let V (b : Fin 2) := physicalT3SiteGenerator G A ((α b, JetMultiIndex.zero), QuotientAddGroup.mk x)
  have hslot (b : Fin 2) :
      (∑ χ : AddChar Q[T] ℂ, (jetLegMultiplier (α b) JetMultiIndex.zero (q b χ) *
        finiteVolumeJetChargeCharacter (α b) (q b χ) x) • ψ (α b) χ) =
      absoluteSitePhase τ (α b) x • V b := by
    simp only [V, physicalT3SiteGenerator, finiteVolumeBBFSiteField, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    rw [chargedAbsoluteSite_eq_quotient τ hτ, smul_smul]
    apply congrArg (fun a : ℂ => a • ψ (α b) χ)
    change _ * (_ * _) = _ * (_ * _)
    ring
  simp only [hslot, map_smul]
  rw [mul_smul]
  exact congrArg (fun U : Algebra G.modes => l i j • U)
    ((ExteriorAlgebra.ιMulti ℂ 2 (M := GeneratorSpace G.modes)).toMultilinearMap.map_smul_univ
      (fun b => absoluteSitePhase τ (α b) x) (fun b => P (V b)))

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

