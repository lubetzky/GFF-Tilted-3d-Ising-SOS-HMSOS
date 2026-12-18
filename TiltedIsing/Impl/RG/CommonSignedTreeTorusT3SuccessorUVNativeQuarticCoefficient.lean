-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeImageRows
import Mathlib.Tactic

/-! # The coefficient of a quartic UV child at its original sites -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The signed native UV history and image sum at the absolute sites of
a quartic child word. The BBF weight and the raw degree factorial are
those of the original cutoff. -/
@[expose] noncomputable def UVQuotientCutoff.nativeImageCoefficient
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : X[T] → HexCoord) {images : Fin (2 * d) → Finset Γ[T]}
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)
    (W : UVJointImageWindow E images) (v : QuotientWord T) : ℂ :=
  ∑ k : ↥F.orders, ∑ h : UVNativeWordHistory F k v.1,
    let p := uvEmittingLabel h.val
    let l i := v.2 (Fin.cast h.property.2.2 i)
    ((v.1.factorial : ℂ) * physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C
      (Fin.elim0 : Fin 0 → E) h.val Fin.elim0) *
      ∑ z ∈ (W k.val h.val v).filter (fun z => ∀ i, (out (z i).1).2 = decide ((p i).2 = 0)),
        (∏ i, physicalT3UVReceivingCoefficient G S O 0 (p i).2 (out (z i).1).1
          (l i).1.1 (l i).2) *
        (∏ i, physicalT3OuterSiteLine cut G.twist r (p i).2
          (o (rgBerezinCoordinateIndex T (p i).1)) (o (out (z i).1).1) (z i).2.val)

private theorem preparedDiagonalSiteCoefficient_eq_zero_of_degree_ne_two
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (D₀ : Fin G.modes → ℂ)
    (v : QuotientWord T) (hv : v.1 ≠ 2) :
    preparedDiagonalSiteCoefficient G D₀ [] v = 0 := by
  rw [preparedDiagonalSiteCoefficient, ite_eq_left rfl]
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro x _
  exact ite_eq_right (fun he => hv (congrArg Sigma.fst he).symm)

private theorem uvJointPointwiseAddress_zeroJets
    {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    {F : UVQuotientCutoff T E} {G : CoefficientRgSampledPhysicalGrid T} {v : QuotientWord T}
    (a : UVJointPointwiseAddress F G v) :
    ∀ i, (v.2 i).1.2 = JetMultiIndex.zero := by
  rw [← a.2.property.2]
  exact fun _ => rfl

/-- A quartic child with nonzero jets contributes zero before the
Gaussian pairing. At the zero-jet words the native image windows
retain precisely the original signed child coefficient. -/
theorem UVQuotientCutoff.jointPointwise_quartic_eq_nativeImageCoefficient
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : X[T] → HexCoord) {images : Fin (2 * d) → Finset Γ[T]}
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)
    (W : UVJointImageWindow E images) (D₀ : Fin G.modes → ℂ)
    (v : QuotientWord T) (hv : v.1 = 4) :
    F.jointPointwise D β ξ hT cut G S O r out o C W D₀ 0 v =
      if ∀ i, (v.2 i).1.2 = JetMultiIndex.zero then
        F.nativeImageCoefficient D β ξ hT G S O cut r out o C W v
      else 0 := by
  have hne2 : v.1 ≠ 2 := by omega
  have hdiag := preparedDiagonalSiteCoefficient_eq_zero_of_degree_ne_two G D₀ v hne2
  by_cases hz : ∀ i, (v.2 i).1.2 = JetMultiIndex.zero
  · rw [ite_eq_left hz]
    rcases v with ⟨n, v⟩
    have he : v = fun i => (((v i).1.1, JetMultiIndex.zero), (v i).2) := by
      funext i
      simp only [← hz i, Prod.mk.eta]
    let α (i : Fin n) := (v i).1.1
    let x (i : Fin n) := (v i).2
    let u : QuotientWord T := ⟨n, fun i => ((α i, JetMultiIndex.zero), x i)⟩
    have ht : (⟨n, v⟩ : QuotientWord T) = u := congrArg (Sigma.mk n) he
    rw [ht] at hdiag ⊢
    have hn : n ≠ 0 := by
      change n = 4 at hv
      omega
    have hsum := F.jointPointwise_empty_eq_nativeImageRows D β ξ hT G S O cut r out o C W D₀
      hn α x
    change physicalT3QuotientTaylorChild _ 0 _ [] u =
      F.nativeImageCoefficient D β ξ hT G S O cut r out o C W u +
        preparedDiagonalSiteCoefficient G D₀ [] u at hsum
    simpa only [physicalT3QuotientTaylorChild, List.length_nil, Nat.factorial_zero, Nat.cast_one,
      inv_one, List.map_nil, sourceDirectionalDerivative, one_mul, hdiag, add_zero] using hsum
  · haveI : IsEmpty (UVJointPointwiseAddress F G v) := ⟨fun a => hz (uvJointPointwiseAddress_zeroJets a)⟩
    rw [ite_eq_right hz, UVQuotientCutoff.jointPointwise, Fintype.sum_empty, hdiag, add_zero]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
