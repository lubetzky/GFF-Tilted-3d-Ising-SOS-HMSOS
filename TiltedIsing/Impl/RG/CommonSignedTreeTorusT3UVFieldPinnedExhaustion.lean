-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPinnedAlternating
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldImageExhaustion
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVCoordinateWindows

/-! # Native first-leg-pinned receiving windows and their signed limits -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach Topology

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

local instance nativeUVFieldWindowUniform (n : ℕ) : IsUniformAddGroup (Algebra n) :=
  SeminormedAddCommGroup.to_isUniformAddGroup

noncomputable local instance nativeUVFieldWindowContinuousSMul (n : ℕ) :
    ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- The finite native image window in the pinned chart. The order index
is the connected power, and the native logarithm has zero order zero.
The finite image cutoff is shared by all positive orders and degrees. -/
@[expose] noncomputable def physicalT3UVPinnedNativeFieldWindow
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord) (U : Finset Γ[T]) :
    ℕ → FiniteVolumeJetIndex Γ[T] → ℂ
  | 0 => 0
  | k+1 =>
    let D := physicalNativeShellChart (movingNativeChart O)
    let c (n : ℕ) (α : Fin (n+2) → Fin 4) (x : Fin (n+2) → Q[T]) :=
      physicalT3UVFieldAlternatingImageFibre
        (fun z => physicalT3UVFieldImageFibreWindow F β ξ hT G S O cut r k o U (n+2)
          (fun j => (z j).1) (fun j => (z j).2)) (fun j => (α j,x j))
    physicalT3UVPinSiteCoefficient G D (fun j =>
      physicalT3UVFieldZeroJetFibre c j.1 j.2.1 (Fin.cons 0 j.2.2))

/-- The native signed windows converge at every pinned receiving
coordinate on the common filter of finite image sets. -/
theorem physicalT3_uvPinnedNativeFieldWindow_tendsto
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord)
    (ho : ∀ q, (o q : X[T]) = q) (k : ℕ) (j : FiniteVolumeJetIndex Γ[T]) :
    Tendsto (fun U => physicalT3UVPinnedNativeFieldWindow F β ξ hT G S O cut r o U k j)
      atTop (𝓝 ((match k with
        | 0 => 0
        | m+1 => physicalT3UVPinnedAlternatingImageFibre F β ξ hT G S O cut r m o) j)) := by
  cases k with
  | zero => exact tendsto_const_nhds
  | succ k =>
    rcases j with ⟨n,a,x⟩
    let y : Fin (n+2) → Q[T] := Fin.cons 0 x
    let α (i : Fin (n+2)) := (a i).1
    simp only [physicalT3UVPinnedNativeFieldWindow, physicalT3UVPinnedAlternatingImageFibre,
      physicalT3UVPinSiteCoefficient, physicalT3UVFieldZeroJetFibre]
    split_ifs
    · apply Tendsto.div_const
      apply Tendsto.const_mul
      simp only [physicalT3UVFieldAlternatingImageFibre]
      apply Tendsto.const_mul
      apply tendsto_finsetSum
      intro σ _
      apply Tendsto.const_mul
      exact physicalT3_uvFieldImageFibreWindow_tendsto F β ξ hT G S O cut r k o ho
        (n+2) (α ∘ σ) (y ∘ σ)
    · exact tendsto_const_nhds

/-- Native image exhaustion commutes with the actual cutoff-zero
projected polynomial at every connected order. The deterministic
quadratic residual is reserved for the planar side of the difference. -/
theorem physicalT3_uvPinnedNativeFieldWindow_projectedLimit_on_member
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (hf : S.family = P.fast i)
    (hy : hf ▸ S.member = y) (r : ℝ) (hr : r ≠ 0)
    (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q) (k : ℕ) :
    let O := P.O i y
    let cut := P.cut i
    let D := physicalNativeShellChart (movingNativeChart O)
    let proj := ExteriorAlgebra.map (G.projection D 0)
    let X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge) := 0
    Tendsto (fun U => proj (physicalT3NativeUVReceivingRowPolynomial G D
      (physicalT3UVPinnedNativeFieldWindow F β ξ hT G S O cut r o U k))) atTop
      (𝓝 (proj (physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r G.sites X 0 k -
        physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites X 0 k • 1))) := by
  intro O cut D proj X
  let row : FiniteVolumeJetIndex Γ[T] → ℂ := match k with
    | 0 => 0
    | m+1 => physicalT3UVPinnedAlternatingImageFibre F β ξ hT G S O cut r m o
  have hPoint : ∀ j, Tendsto (fun U => physicalT3UVPinnedNativeFieldWindow F β ξ hT G S O cut r o U k j)
      atTop (𝓝 (row j)) :=
    physicalT3_uvPinnedNativeFieldWindow_tendsto F β ξ hT G S O cut r o ho k
  have hLimit := proj.toLinearMap.continuous_of_finiteDimensional.continuousAt.tendsto.comp
    (nativeUVReceivingRowPolynomial_tendsto G D hPoint)
  have hRead : proj (physicalT3NativeUVReceivingRowPolynomial G D row) =
      proj (physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r G.sites X 0 k -
        physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites X 0 k • 1) := by
    cases k with
    | zero =>
      obtain ⟨hf0, hv0⟩ := physicalT3_uvNativeFieldOrder_zero F β ξ hT G S O cut r
      congr 1
      rw [hf0, hv0, zero_smul, sub_zero]
      simp [row, physicalT3NativeUVReceivingRowPolynomial, finiteVolumeJetRowPolynomial,
        finiteVolumeJetRowSymbol]
    | succ k =>
      exact physicalT3_uvNativeFieldOrder_eq_pinnedAlternatingImageFibre P i y F β hβ ξ hξ
        hT G S hf hy r hr k o ho
  rw [← hRead]
  exact hLimit

end TiltedIsing.Impl.RG.Packet3
