-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalOrderSum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalEmitterSupport
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalReceiverGauge
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionFieldLength

/-! # The signed long principal component at the physical section cut -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51 PhysicalT3Successor Filter
open scoped Classical ENNReal FirstSourceGaussianBanach

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- The masked image budget bounds the negative principal contribution with the full
receiver, at the literal physical cut, after a reciprocal change of field units. The rate may be lowered to the common component rate. -/
theorem physicalT3_uvLongPrincipalSignedInput_of_gaugedOrderDegreeBudgets
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff)
    {κ ρ sc C₀ δ a H rate : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hsc : 0 < sc) (ha : 0 ≤ a)
    (hH : F.shapeConstant ≤ H) (hshape : rgTorusShapeNorm T ≤ H)
    (hChartRate : κ * Real.sqrt (48 * H ^ 2) ≤ a / 2)
    (hRate : rate ≤ (a / 2) * Real.sqrt (1 / (24 * H))) (hB : 0 ≤ C₀ * δ)
    (patch : ℕ × Finset HexVertex → Finset HexVertex)
    (S : ℕ × Finset HexVertex → Finset Pt) (hRoot : ∀ t, 0 ∈ S t) (u : ℂ) (hu : u ≠ 0)
    (C : (ℕ × Finset HexVertex) → Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (receive : ∀ t, (Fin (Fintype.card X[T]) × Fin 2) → JetLeg × S t → ℂ) :
    let V t := uvSectionEndpoints F T 0 (patch t)
    let masked t (e : Fin (Fintype.card X[T]) × Fin 2) u :=
      if (if e.2 = 0 then blackVertex else whiteVertex)
          (uvSectionOwners T 0 (rgBerezinCoordinateIndex T e.1)) ∈ patch t
      then receive t e u else 0
    let gauged t (e : Fin (Fintype.card X[T]) × Fin 2) z :=
      (if e.2 = 0 then u else u⁻¹) * masked t e z
    let len k (j : FiniteVolumeJetIndex Γ[T]) := uvSectionFieldLength F hT 0 (k := k)
      (d := j.1+2)
    let M t k (j : FiniteVolumeJetIndex Γ[T]) := match k with
      | 0 => 0
      | k+1 => if Even (j.1+2) then
          uvFieldLongPrincipalImageMass F β ξ hT cut G.twist (C t) (V t) j
            (S t) (hRoot t) (gauged t) (len k j)
        else 0
    (∀ᶠ t in SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex)),
      ∃ B : ℕ → ℕ → ℝ≥0∞,
        (∀ k n, (∑ α : Fin (n+2) → JetLeg, ∑ q : Fin (n+1) → Pt ⧸ Γ[T],
          ENNReal.ofReal (finiteVolumeJetChartWeight Γ[T] 0 ρ sc ⟨n, α, q⟩ *
            M t k ⟨n, α, q⟩)) ≤ B k n) ∧
        (∑' k, ∑' n, B k n) ≤ ENNReal.ofReal
          (C₀ * δ * Real.exp (-a * Real.sqrt (sc * (vacuumTreeSystole T / 4))))) →
    PhysicalT3UVSectionS8Mass Γ[T] κ ρ sc T.scale C₀ rate δ
      (fun t k j => match k with
        | 0 => 0
        | k+1 => if Even (j.1+2) then
            -uvFieldLongPrincipalRow F β ξ hT cut G.twist (C t) (V t) j
              (uvFieldSectionImageReceiving G D (S t) (hRoot t) j.2.1 j.2.2 (receive t)) (len k j)
          else 0) := by
  intro V masked gauged len M hBudget
  have hImage (t : ℕ × Finset HexVertex) (k : ℕ) (j : FiniteVolumeJetIndex Γ[T]) :
      uvFieldLongPrincipalImageMass F β ξ hT cut G.twist (C t) (V t) j
        (S t) (hRoot t) (gauged t) (len k j) =
      uvFieldLongPrincipalImageMass F β ξ hT cut G.twist (C t) (V t) j
        (S t) (hRoot t) (receive t) (len k j) :=
    (uvFieldLongPrincipalImageMass_eq_of_receiverGauge F β ξ hT cut G.twist (C t)
      (V t) j (S t) (hRoot t) (masked t) u hu (len k j)).trans
      (uvFieldLongPrincipalImageMass_eq_of_sectionEmitterMask F β ξ hT cut G.twist (C t)
        0 (patch t) j (S t) (hRoot t) (receive t) (len k j))
  have hMass := physicalT3_uvLongPrincipalS8Mass_of_orderDegreeBudgets F β ξ hT G D cut
    hκ hρ hsc ha hH hshape hChartRate hB V S hRoot C receive len (by
      filter_upwards [hBudget] with t ht
      obtain ⟨B, hByDegree, hTotal⟩ := ht
      refine ⟨B, ?_, hTotal⟩
      intro k n
      cases k with
      | zero => exact hByDegree 0 n
      | succ k =>
        simpa only [M, hImage t k] using hByDegree (k+1) n)
  intro I
  filter_upwards [hMass I] with t ht
  refine le_trans ?_ (ht.trans ?_)
  · apply le_of_eq
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rcases p with ⟨k, j⟩
    cases k with
    | zero => rfl
    | succ k =>
      by_cases he : Even (j.1+2)
      · simp only [ite_eq_left he, norm_neg]
      · simp only [ite_eq_right he]
  · exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hRate) (Real.sqrt_nonneg _))) hB

end TiltedIsing.Impl.RG.Packet3
