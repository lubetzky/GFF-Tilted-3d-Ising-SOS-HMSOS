-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneFastAddressRestrict
import Mathlib.Tactic

/-! # The masked compensated children of every order as sums over one address carrier

For a pattern set `Zs` inside the patch inputs and a carrier of fast addresses over `Zall ⊇ Zs`
and any order set `O`, the masked compensated child `physicalT3NativeUVPlanarCompensatedWindowRawMask`
of order `z` is, at every word of at least two legs inside the output window, the sum of the
weights of the addresses of order `z` all of whose patterns lie in `Zs`. For `z = 0` this is the
compensator address, for `z = z' + 1` the fast addresses of primitive order `z'`. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

attribute [local instance] nativeUVPlanarOuterImagesOrder

/-- **The masked child of order `z` as a sum over a common address carrier.** -/
theorem physicalT3_compensatedWindowMask_eq_sum_addresses
    {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (e : Fin 2 → CoefficientRgEdge)
    (sites : ℕ ≃ HexCoord) (patch : Finset HexVertex)
    (Zs Zall : Finset TorusFirstTreesPlanarInput) (hsub : Zs ⊆ Zall)
    (hZ : ∀ a ∈ Zs, a.support ⊆ patch) (O : Finset ℕ) {n d : ℕ}
    (loc : HexVertex → Fin n) (x : Fin n → Pt)
    (hsite : ∀ v ∈ patch, x (loc v) = torusFirstStepModeCoordinates v.1)
    (z : ℕ) (hO : ∀ z', z = z' + 1 → z' ∈ O) (m : ℕ) (α : Fin m → JetLeg) (w : Fin m → Pt)
    (hm : 2 ≤ m)
    (hS : Finset.univ.image (initialEndpoint_originalTuple (fun j => (α j).1) (fun j => -w j)) ⊆
      firstTreeWindowSupport sites d) :
    let F := P.K i
    let site (j : Fin d) := -firstTreeWindowSite sites d j
    let fast : Matrix (Fin n) (Fin n) ℂ := fun u v => F.covariance.kernel y (x u - x v)
    let B (u : Fin n) (j : Fin d) := (Real.sqrt P.C.scale : ℂ) * F.externalKernel y (x u - site j)
    let A (u : Fin n) (j : Fin d) := (Real.sqrt P.C.scale : ℂ)⁻¹ * F.externalKernel y (site j - x u)
    let emit := firstStepGaussianLinearGeneratorMap B A
    let amp := vacuumPlanarWindowAmplitude D β ξ F.weights e 0
    let Jc := JetKernel.localize (P.O i y).shell.p (P.O i y).shell.dStar.val
      (coefficientRgCompensatingJet y.val)
    physicalT3NativeUVPlanarCompensatedWindowRawMask Q P i y sites (uvPlanarFitsIn Zs) z m α w =
      ∑ h : UVPlaneFastRawAddress Zall O d,
        if uvPlaneFastAddressOrder h = z ∧ uvPlaneFastAddressInPatterns Zs h then
          UVPlaneFastRawAddress.weight fast loc emit amp sites Jc [] m α w h else 0 := by
  classical
  intro F site fast B A emit amp Jc
  cases z with
  | zero =>
    simp only [physicalT3NativeUVPlanarCompensatedWindowRawMask]
    rw [Fintype.sum_sum_type, Fintype.sum_unique]
    have hr : ∀ h : (Σ k : O, Σ _ : Finset (Fin (2*d)), Σ P : Fin (k.val+1) → Zall,
        PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d),
        ¬ (uvPlaneFastAddressOrder (Sum.inr h : UVPlaneFastRawAddress Zall O d) = 0 ∧
          uvPlaneFastAddressInPatterns Zs (Sum.inr h : UVPlaneFastRawAddress Zall O d)) := by
      rintro ⟨k, J, P, h⟩ ⟨h0, -⟩
      exact Nat.succ_ne_zero _ h0
    rw [Finset.sum_eq_zero (fun h _ => ite_eq_right (hr h)), add_zero]
    simp [uvPlaneFastAddressOrder, uvPlaneFastAddressInPatterns, UVPlaneFastRawAddress.weight, Jc]
  | succ z' =>
    have hz' : z' ∈ O := hO z' rfl
    have hch := physicalT3_outerWindowRawMask_eq_sum_fastRows Q P i y e sites patch Zs hZ loc x
      hsite Jc z' m α w hm hS
    change physicalT3NativeUVPlanarOuterWindowRawMask Q P i y sites (uvPlanarFitsIn Zs) z' m α w = _
    rw [hch]
    have hO1 : ({z'} : Finset ℕ) ⊆ O := by
      intro a ha
      rw [Finset.mem_singleton.mp ha]
      exact hz'
    have hemb := uvPlaneFastAddress_sum_embed hsub hO1
      (fun h => if h.isRight then
        UVPlaneFastRawAddress.weight fast loc emit amp sites Jc [] m α w h else 0)
    have hw (h : UVPlaneFastRawAddress Zs {z'} d) :
        (if (uvPlaneFastAddressEmbed hsub hO1 h).isRight then
          UVPlaneFastRawAddress.weight fast loc emit amp sites Jc [] m α w
            (uvPlaneFastAddressEmbed hsub hO1 h) else 0) =
        if h.isRight then UVPlaneFastRawAddress.weight fast loc emit amp sites Jc [] m α w h
          else 0 := by
      rcases h with u | ⟨k, I, P, h⟩
      · rfl
      · simp only [uvPlaneFastAddressEmbed, Sum.isRight_inr, ite_true]
        exact uvPlaneFastAddress_weight_embed hsub hO1 fast loc emit amp sites Jc [] α w
          (Sum.inr ⟨k, I, P, h⟩)
    simp only [hw] at hemb
    rw [hemb]
    refine Finset.sum_congr rfl fun h _ => ?_
    rcases h with u | ⟨k, I, P, h⟩
    · simp [uvPlaneFastAddressOrder, uvPlaneFastAddressInRange]
    · simp only [uvPlaneFastAddressOrder, uvPlaneFastAddressInPatterns, uvPlaneFastAddressInRange,
        Sum.isRight_inr, ite_true, Nat.add_right_cancel_iff, Finset.mem_singleton]

end TiltedIsing.Impl.RG.Packet3
