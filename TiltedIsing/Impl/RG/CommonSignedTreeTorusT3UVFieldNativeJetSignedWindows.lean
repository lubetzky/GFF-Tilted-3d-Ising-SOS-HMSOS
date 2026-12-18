-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetVertexWindow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldDifferenceWindow

/-! # Signed limits with derivative-labelled native receiving windows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach Topology

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

local instance nativeJetSignedWindowUniform (n : ℕ) : IsUniformAddGroup (Algebra n) :=
  SeminormedAddCommGroup.to_isUniformAddGroup

/-- Exhaust the finite native endpoint set by its first (n) entries.
The cutoff parameter is independent of the torus and the twist. -/
@[expose] noncomputable def uvNativeFieldEndpointWindow (T : RGTorusShape) (n : ℕ) :
    Finset (UVNativeFieldEndpoint T) :=
  Finset.univ.filter (fun p => ((Fintype.equivFin _ p : Fin _) : ℕ) < n)

/-- The natural-number cutoff is cofinal in the finite native windows. -/
theorem uvNativeFieldEndpointWindow_tendsto (T : RGTorusShape) :
    Tendsto (uvNativeFieldEndpointWindow T) atTop atTop := by
  apply tendsto_atTop.2
  intro U
  filter_upwards [eventually_ge_atTop (Fintype.card (UVNativeFieldEndpoint T))] with n hn
  intro p _
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Fintype.equivFin _ p).isLt.trans_le hn)⟩

/-- Join the derivative-labelled native histories to an independent,
centered planar exhaustion. The planar order-zero row is subtracted
before the signed comparison and the same planar orders retain their
endpoint sum. -/
theorem physicalT3_uvFieldWindow_signedLimits_of_derivativeNative_and_planarWindows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
    {Ξ L : Type} [TopologicalSpace Ξ] (l : Filter L) (F : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = P.fast i)
    (hy : hf ▸ frame.member = y) {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (hden : ∀ j, physicalTorusUVJetFactor G frame (P.O i y) 0 j ≠ 0)
    (r : ℝ) (hr : r ≠ 0) (plane : ℕ → Algebra G.modes) (endpoint jet : Algebra G.modes)
    (pw : L → ℕ → FiniteVolumeJetIndex Γ[T] → ℂ)
    (pr : ℕ → FiniteVolumeJetIndex Γ[T] → ℂ) :
    let O := P.O i y
    let D := physicalNativeShellChart (movingNativeChart O)
    let proj := ExteriorAlgebra.map (G.projection D 0)
    let X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge) := 0
    let native := physicalT3UVPinnedNativeJetVertexWindow F β ξ hT G frame O ix (P.cut i) r
    let residual (k : ℕ) : FiniteVolumeJetIndex Γ[T] → ℂ := if k = 0 then pr 0 else 0
    let window (t : ℕ × L) k j :=
      native (uvNativeFieldEndpointWindow T t.1) k j - (pw t.2 k j - residual k j)
    let row k j := native Finset.univ k j - (pr k j - residual k j)
    HasSum (fun k => proj (plane k)) (proj endpoint) →
    (∀ k j, Tendsto (fun t => pw t k j) l (𝓝 (pr k j))) →
    (∀ k n (a : Fin (n+2) → JetLeg), ¬ InfraredBalancedLabels (fun j => (a j).1) →
      ∀ x, pr k ⟨n,a,x⟩ = 0) →
    (∀ k, Tendsto (fun t => proj (physicalT3NativeUVReceivingRowPolynomial G D (pw t k) -
      if k = 0 then jet else 0)) l (𝓝 (proj (plane k)))) →
    proj (physicalT3NativeUVReceivingRowPolynomial G D (pr 0)) = proj jet →
    HasSum (fun k => proj (plane k)) (proj endpoint) ∧
      (∀ k j, Tendsto (fun t => window t k j) (atTop ×ˢ l) (𝓝 (row k j))) ∧
      (∀ k n (a : Fin (n+2) → JetLeg), ¬ InfraredBalancedLabels (fun j => (a j).1) →
        ∀ x, row k ⟨n,a,x⟩ = 0) ∧
      (∀ k, Tendsto (fun t => proj (physicalT3NativeUVReceivingRowPolynomial G D (window t k)))
        (atTop ×ˢ l) (𝓝 (proj
          (physicalTorusUVSiteFieldLogOrder F β ξ hT G frame O (P.cut i) r G.sites X 0 k -
            physicalTorusUVSiteLogOrder F β ξ hT G frame O (P.cut i) r G.sites X 0 k • 1 - plane k)))) := by
  intro O D proj X native residual window row hSum hPoint hBal hPlane hJet
  have hNatEq : native =ᶠ[atTop] fun _ => native Finset.univ :=
    physicalT3_uvPinnedNativeJetVertexWindow_eventuallyEq F β ξ hT G frame O ix (P.cut i) r
  refine ⟨hSum, ?_, ?_, ?_⟩
  · intro k j
    have hn := hNatEq.fun_comp (fun a => a k j)
    have hNative : Tendsto (fun t => native t k j) atTop (𝓝 (native Finset.univ k j)) :=
      tendsto_const_nhds.congr' hn.symm
    have hNat := hNative.comp (uvNativeFieldEndpointWindow_tendsto T)
    exact (hNat.comp tendsto_fst).sub (((hPoint k j).sub_const (residual k j)).comp tendsto_snd)
  · intro k n a ha x
    have hn := physicalT3_uvPinnedNativeJetVertexWindow_univ_eq_zero_of_unbalanced
      P i y F β hβ ξ hξ hT G frame hf hy ix hden r k n a ha x
    have hR : residual k ⟨n,a,x⟩ = 0 := by
      by_cases hk : k = 0 <;> simp [residual, hk, hBal 0 n a ha x]
    simp only [row, hBal k n a ha x, hR, sub_zero]
    exact hn
  · intro k
    have hR : proj (physicalT3NativeUVReceivingRowPolynomial G D (residual k)) =
        proj (if k = 0 then jet else 0) := by
      by_cases hk : k = 0
      · simpa only [hk, residual, ite_true] using hJet
      · simp only [residual, ite_eq_right hk, map_zero]
        simp [physicalT3NativeUVReceivingRowPolynomial, finiteVolumeJetRowPolynomial, finiteVolumeJetRowSymbol]
    have hP : Tendsto (fun t => proj (physicalT3NativeUVReceivingRowPolynomial G D
        (fun j => pw t k j - residual k j))) l (𝓝 (proj (plane k))) := by
      simpa only [physicalT3_uvReceivingRowPolynomial_sub, map_sub, hR] using hPlane k
    have hN := physicalT3_uvPinnedNativeJetVertexWindow_projectedLimit_on_member
      P i y F β hβ ξ hξ hT G frame hf hy ix hden r hr k
    have hNat := hN.comp (uvNativeFieldEndpointWindow_tendsto T)
    have hDiff := (hNat.comp (tendsto_fst (f := atTop) (g := l))).sub (hP.comp tendsto_snd)
    simpa only [window, physicalT3_uvReceivingRowPolynomial_sub, map_sub, Function.comp_apply] using hDiff

end TiltedIsing.Impl.RG.Packet3
