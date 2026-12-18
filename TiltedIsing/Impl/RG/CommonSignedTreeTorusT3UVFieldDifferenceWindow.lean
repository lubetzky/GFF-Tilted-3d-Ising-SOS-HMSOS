-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPinnedExhaustion
import Mathlib.Order.Filter.Prod

/-! # Joining native and planar cutoff-zero receiving windows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach Topology

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

local instance nativeUVDifferenceWindowUniform (n : ℕ) : IsUniformAddGroup (Algebra n) :=
  SeminormedAddCommGroup.to_isUniformAddGroup

/-- Subtract the signed receiving rows before applying the shifted-grid
polynomial. The finite linear readout preserves this subtraction. -/
theorem physicalT3_uvReceivingRowPolynomial_sub
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (D : AdaptedInfraredCutoffData)
    (u v : FiniteVolumeJetIndex Γ[T] → ℂ) :
    physicalT3NativeUVReceivingRowPolynomial G D (fun j => u j - v j) =
      physicalT3NativeUVReceivingRowPolynomial G D u - physicalT3NativeUVReceivingRowPolynomial G D v := by
  simp only [physicalT3NativeUVReceivingRowPolynomial, finiteVolumeJetRowPolynomial,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · simp only [finiteVolumeJetRowSymbol, tsum_fintype, sub_mul, Finset.sum_sub_distrib,
      mul_sub, sub_smul]
  · exact (sub_zero _).symm

/-- Join the actual native image windows to independently exhausted
planar receiving rows. The supplied planar window includes its signed
order-zero residual subtraction. The same planar orders retain their
endpoint sum in the joined limits. -/
theorem physicalT3_uvFieldWindow_signedLimits_of_planarCoordinateWindows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
    {Ξ L : Type} [TopologicalSpace Ξ] (l : Filter L) (F : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (hf : S.family = P.fast i)
    (hy : hf ▸ S.member = y) (r : ℝ) (hr : r ≠ 0)
    (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q)
    (plane : ℕ → Algebra G.modes) (endpoint : Algebra G.modes)
    (pw : L → ℕ → FiniteVolumeJetIndex Γ[T] → ℂ)
    (pr : ℕ → FiniteVolumeJetIndex Γ[T] → ℂ) :
    let O := P.O i y
    let cut := P.cut i
    let D := physicalNativeShellChart (movingNativeChart O)
    let proj := ExteriorAlgebra.map (G.projection D 0)
    let X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge) := 0
    let nativeRow (k : ℕ) : FiniteVolumeJetIndex Γ[T] → ℂ := match k with
      | 0 => 0
      | m+1 => physicalT3UVPinnedAlternatingImageFibre F β ξ hT G S O cut r m o
    let window (t : Finset Γ[T] × L) k j :=
      physicalT3UVPinnedNativeFieldWindow F β ξ hT G S O cut r o t.1 k j - pw t.2 k j
    HasSum (fun k => proj (plane k)) (proj endpoint) →
    (∀ k j, Tendsto (fun V => pw V k j) l (𝓝 (pr k j))) →
    (∀ k, Tendsto (fun V => proj (physicalT3NativeUVReceivingRowPolynomial G D (pw V k)))
      l (𝓝 (proj (plane k)))) →
    HasSum (fun k => proj (plane k)) (proj endpoint) ∧
    (∀ k j, Tendsto (fun t => window t k j) (atTop ×ˢ l) (𝓝 (nativeRow k j - pr k j))) ∧
    (∀ k, Tendsto (fun t => proj (physicalT3NativeUVReceivingRowPolynomial G D (window t k)))
      (atTop ×ˢ l) (𝓝 (proj (physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r G.sites X 0 k -
        physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites X 0 k • 1 - plane k)))) := by
  intro O cut D proj X nativeRow window hSum hPoint hPlane
  refine ⟨hSum, ?_, ?_⟩
  · intro k j
    exact ((physicalT3_uvPinnedNativeFieldWindow_tendsto F β ξ hT G S O cut r o ho k j).comp
      tendsto_fst).sub ((hPoint k j).comp tendsto_snd)
  · intro k
    have hNat : Tendsto (fun U => proj (physicalT3NativeUVReceivingRowPolynomial G D
        (physicalT3UVPinnedNativeFieldWindow F β ξ hT G S O cut r o U k))) atTop
        (𝓝 (proj (physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r G.sites X 0 k -
          physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites X 0 k • 1))) :=
      physicalT3_uvPinnedNativeFieldWindow_projectedLimit_on_member P i y F β hβ ξ hξ
        hT G S hf hy r hr o ho k
    have hJoined := (hNat.comp (tendsto_fst (f := atTop) (g := l))).sub
      ((hPlane k).comp tendsto_snd)
    simp only [window, physicalT3_uvReceivingRowPolynomial_sub, map_sub]
    simpa only [map_sub, Function.comp_apply] using hJoined

end TiltedIsing.Impl.RG.Packet3
