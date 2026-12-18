-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalS8

/-! # Connected-order and chart summation for the long principal contribution -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51 Filter
open scoped Classical ENNReal FirstSourceGaussianBanach

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- A nonnegative mass over connected orders and relative jet coordinates
can be charged to one budget per order and degree. The finite consumer window
may mix arbitrary orders and degrees. -/
theorem uvLongPrincipal_chartWindow_le_of_orderDegreeBudget
    (T : RGTorusShape) (mass : ℕ → FiniteVolumeJetIndex Γ[T] → ℝ)
    (hmass : ∀ k j, 0 ≤ mass k j) (B : ℕ → ℕ → ℝ≥0∞)
    (hB : ∀ k n, (∑ α : Fin (n+2) → JetLeg, ∑ q : Fin (n+1) → Pt ⧸ Γ[T],
      ENNReal.ofReal (mass k ⟨n, α, q⟩)) ≤ B k n)
    {cap : ℝ} (hcap : 0 ≤ cap)
    (hSum : (∑' k, ∑' n, B k n) ≤ ENNReal.ofReal cap)
    (I : Finset (ℕ × FiniteVolumeJetIndex Γ[T])) :
    ∑ p ∈ I, mass p.1 p.2 ≤ cap := by
  have htotal : (∑' p : ℕ × FiniteVolumeJetIndex Γ[T],
      ENNReal.ofReal (mass p.1 p.2)) ≤ ENNReal.ofReal cap := by
    rw [ENNReal.tsum_prod']
    refine le_trans ?_ hSum
    apply ENNReal.tsum_le_tsum
    intro k
    rw [ENNReal.tsum_sigma']
    apply ENNReal.tsum_le_tsum
    intro n
    rw [ENNReal.tsum_prod']
    simpa only [tsum_fintype] using hB k n
  have hfin : ENNReal.ofReal (∑ p ∈ I, mass p.1 p.2) ≤ ENNReal.ofReal cap := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => hmass p.1 p.2)]
    exact (ENNReal.sum_le_tsum I).trans htotal
  exact (ENNReal.ofReal_le_ofReal_iff hcap).mp hfin

/-- Sum the principal history budgets over both connected order and chart
degree, then pass through the systole estimate to the signed S-8 row. -/
theorem physicalT3_uvLongPrincipalS8Mass_of_orderDegreeBudgets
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
    let M t k (j : FiniteVolumeJetIndex Γ[T]) := match k with
      | 0 => 0
      | k+1 => if Even (j.1+2) then
          uvFieldLongPrincipalImageMass F β ξ hT cut G.twist (C t) (V t) j
            (S t) (hRoot t) (receive t) (len k j)
        else 0
    let cap := C₀ * δ * Real.exp (-a * Real.sqrt (sc * (vacuumTreeSystole T / 4)))
    (∀ᶠ t in SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex)),
      ∃ B : ℕ → ℕ → ℝ≥0∞,
        (∀ k n, (∑ α : Fin (n+2) → JetLeg, ∑ q : Fin (n+1) → Pt ⧸ Γ[T],
          ENNReal.ofReal (finiteVolumeJetChartWeight Γ[T] 0 ρ sc ⟨n, α, q⟩ *
            M t k ⟨n, α, q⟩)) ≤ B k n) ∧
        (∑' k, ∑' n, B k n) ≤ ENNReal.ofReal cap) →
    PhysicalT3UVSectionS8Mass Γ[T] κ ρ sc T.scale C₀
      ((a / 2) * Real.sqrt (1 / (24 * H))) δ
      (fun t k j => match k with
        | 0 => 0
        | k+1 => if Even (j.1+2) then
            uvFieldLongPrincipalRow F β ξ hT cut G.twist (C t) (V t) j
              (uvFieldSectionImageReceiving G D (S t) (hRoot t) j.2.1 j.2.2 (receive t)) (len k j)
          else 0) := by
  intro M cap hBudget
  apply physicalT3_uvLongPrincipalS8Mass_of_systoleImageMass F β ξ hT G D cut
    hκ hρ hsc ha hH hshape hrate hB V S hRoot C receive len
  intro I
  filter_upwards [hBudget] with t ht
  obtain ⟨B, hByDegree, hTotal⟩ := ht
  refine uvLongPrincipal_chartWindow_le_of_orderDegreeBudget T
    (fun k j => finiteVolumeJetChartWeight Γ[T] 0 ρ sc j * M t k j)
    (fun k j => mul_nonneg (finiteVolumeJetChartWeight_pos Γ[T] 0 ρ sc hρ hsc j).le ?_)
    B hByDegree (mul_nonneg hB (Real.exp_nonneg _)) hTotal I
  cases k with
  | zero => exact le_rfl
  | succ k =>
    dsimp only [M]
    split
    · unfold uvFieldLongPrincipalImageMass
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => by split <;> positivity
    · exact le_rfl

end TiltedIsing.Impl.RG.Packet3
