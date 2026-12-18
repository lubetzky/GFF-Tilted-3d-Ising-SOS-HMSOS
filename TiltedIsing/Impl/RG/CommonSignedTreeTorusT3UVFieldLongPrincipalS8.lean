-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalChartDecay

/-! # The signed principal branch in the S-8 chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51 Filter
open scoped Classical FirstSourceGaussianBanach

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- Pass from the joint absolute image budget to the signed principal bound.
The image budget keeps the jet, degree and factorial weights. The separate rate
comparison pays for the chart diameter from the systole decay. -/
theorem physicalT3_uvLongPrincipalS8Mass_of_systoleImageMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff)
    {κ ρ sc C₀ δ a H : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hsc : 0 < sc) (ha : 0 ≤ a)
    (hH : F.shapeConstant ≤ H) (hshape : rgTorusShapeNorm T ≤ H)
    (hrate : κ * Real.sqrt (48 * H ^ 2) ≤ a / 2) (hB : 0 ≤ C₀ * δ)
    (V : ℕ × Finset HexVertex → Finset (UVNativeFieldEndpoint T))
    (S : ℕ × Finset HexVertex → Finset Pt) (hRoot : ∀ t, 0 ∈ S t)
    (C : (ℕ × Finset HexVertex) →
      Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (receive : ∀ t, (Fin (Fintype.card X[T]) × Fin 2) → JetLeg × S t → ℂ)
    (len : ∀ (k : ℕ) (j : FiniteVolumeJetIndex Γ[T]),
      Equiv.Perm (Fin (j.1+2)) → UVNativeFieldHistory T k → Option ℝ) :
    let M t (p : ℕ × FiniteVolumeJetIndex Γ[T]) := match p.1 with
      | 0 => 0
      | k+1 => if Even (p.2.1+2) then
          uvFieldLongPrincipalImageMass F β ξ hT cut G.twist (C t) (V t) p.2
            (S t) (hRoot t) (receive t) (len k p.2)
        else 0
    (∀ A : Finset (ℕ × FiniteVolumeJetIndex Γ[T]),
      ∀ᶠ t in SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex)),
        ∑ p ∈ A, finiteVolumeJetChartWeight Γ[T] 0 ρ sc p.2 * M t p ≤
          C₀ * δ * Real.exp (-a * Real.sqrt (sc * (vacuumTreeSystole T / 4)))) →
    PhysicalT3UVSectionS8Mass Γ[T] κ ρ sc T.scale C₀
      ((a / 2) * Real.sqrt (1 / (24 * H))) δ
      (fun t k j => match k with
        | 0 => 0
        | k+1 => if Even (j.1+2) then
            uvFieldLongPrincipalRow F β ξ hT cut G.twist (C t) (V t) j
              (uvFieldSectionImageReceiving G D (S t) (hRoot t) j.2.1 j.2.2 (receive t)) (len k j)
          else 0) := by
  intro M hMass
  apply physicalT3_uvLongPrincipalS8Mass_of_imageMass F β ξ hT G D cut hρ hsc V S hRoot C receive len
  intro A
  filter_upwards [hMass A] with t ht
  refine uvLongPrincipal_chartSum_le_of_systoleMass F hT hκ hρ hsc ha hH hshape hrate
    hB A (M t) ?_ ht
  intro p _
  unfold M
  split
  · exact le_rfl
  · split
    · unfold uvFieldLongPrincipalImageMass
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => by split <;> positivity
    · exact le_rfl

end TiltedIsing.Impl.RG.Packet3
