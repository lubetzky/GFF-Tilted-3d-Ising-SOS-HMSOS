-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarFactor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVSmoothWord
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartWordReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartSlottedWord

/-! # A chart row on the original allocated planar history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The signed planar history received onto absolute quotient sites.
The emission uses the original lifted slot and the chart stores its
zero-jet coefficient with the usual degree factorial. -/
@[expose] noncomputable def physicalFieldBarePlanarSmoothChart
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {r m l n : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (owner : Fin (m+1) → Fin (r+1))
    (u : VacuumPlanarTuple T e owner) (h : UVPlaneFastTupleHistory u.val.1)
    (hn : n+2 = h.degree) (src : Fin l → Q[T])
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) : SourcedJetChart Γ[T] :=
  let b := physicalFieldBarePlanarBBFFactor D β ξ w G S O e owner u h
  let v i := physicalFieldBarePlanarSmoothWave G S O (h.emitter (Fin.cast hn i)).2
  let L (a : Fin (n+2) → Fin 4) : Fin (n+2) → JetLeg := fun i => (a i, JetMultiIndex.zero)
  let F (a : Fin (n+2) → Fin 4) (x : Fin (n+2) → Q[T]) :=
    b * ∏ i, physicalT3AssignedSiteReadout G (v i) (a i) (x i)
  sourcedJetChartOfDegree Γ[T] src 2 κ ρ s hρ hs n
    (fun a x => ((n+2).factorial : ℂ) * Function.extend L (fun b => F b x) (fun _ => 0) a)

/-- The smooth planar row represents the retained bare word on the
native active modes. Its norm sees the original signed factor and
every received field position, with the shell area and degree weights. -/
theorem physicalFieldBarePlanarSmoothChart_projected_word
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {r m l n cap : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (owner : Fin (m+1) → Fin (r+1))
    (u : VacuumPlanarTuple T e owner) (h : UVPlaneFastTupleHistory u.val.1)
    (hn : n+2 = h.degree) (hcap : n < cap) (src : Fin l → Q[T])
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (S₀ : Finset (Fin G.modes))
    (hSupport : ∀ i ∈ S₀, nativeAdaptedInfraredCutoff (movingNativeChart O) 0
      (physicalT3NativeMomentum G (movingNativeChart O) i) ≠ 0) :
    let A := movingNativeChart O
    let ψ a x := physicalT3SiteGenerator G A (a,x)
    let active := finiteVolumeActiveModeProjection S₀
    let b := physicalFieldBarePlanarBBFFactor D β ξ w G S O e owner u h
    let v i := physicalFieldBarePlanarRetainedWave G S O 0 (h.emitter (Fin.cast hn i)).2
    let V i := physicalFieldBarePlanarSmoothWave G S O (h.emitter (Fin.cast hn i)).2
    let F (a : Fin (n+2) → Fin 4) (x : Fin (n+2) → Q[T]) :=
      b * ∏ i, physicalT3AssignedSiteReadout G (V i) (a i) (x i)
    let chart := physicalFieldBarePlanarSmoothChart D β ξ w G S O e owner u h hn src κ ρ s hρ hs
    ExteriorAlgebra.map active (sourcedJetChartPolynomial Γ[T] src κ ρ s cap ψ chart) =
      ExteriorAlgebra.map active (b • ExteriorAlgebra.ιMulti ℂ (n+2) v) ∧
    ‖chart‖ = (∑ a, ∑ x, (ρ * Real.sqrt s)^(n+2) / s^2 *
      (Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim src x))) * ‖F a x‖)) := by
  intro A ψ active b v V F chart
  let L (a : Fin (n+2) → Fin 4) : Fin (n+2) → JetLeg := fun i => (a i, JetMultiIndex.zero)
  let ext a x := Function.extend L (fun j => F j x) (fun _ => 0) a
  have hL : Function.Injective L := by
    intro a c hEq
    funext i
    exact congrArg Prod.fst (congrFun hEq i)
  let emb : (Fin (n+2) → Fin 4) ↪ (Fin (n+2) → JetLeg) := ⟨L, hL⟩
  have hzero a (ha : ¬ ∃ i, emb i = a) x : ext a x = 0 :=
    Function.extend_apply' _ _ _ ha
  have hval a x : ext (emb a) x = F a x := hL.extend_apply _ _ _
  obtain ⟨hp, hm⟩ := sourcedJetChartOfDegree_rawWord_readout_and_norm Γ[T] src κ ρ s hρ hs
    hcap ψ ext
  change sourcedJetChartPolynomial Γ[T] src κ ρ s cap ψ chart = _ at hp
  change ‖chart‖ = _ at hm
  constructor
  · have hagree i : active (v i) = active (V i) :=
      (physicalFieldBarePlanarSmoothWave_eq_on_active G S O _ hSupport).symm
    have hread := (uvSiteWord_projected_readout_and_sum_norm_of_agree G A active V v b hagree).1
    rw [hp, sum_extended_word emb _ (fun a ha => by simp [hzero a ha])]
    simp_rw [hval]
    simpa only [map_sum, map_smul, ψ, emb, L, F, Function.Embedding.coeFn_mk] using hread.symm
  · rw [hm, sum_extended_word emb _ (fun a ha => by simp [hzero a ha])]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
    have horder : jetWordOrder (emb a) = 0 := by
      simp [emb, L, jetWordOrder, JetMultiIndex.order, JetMultiIndex.zero]
    have hpow : ρ ^ (n+2) * s ^ ((n+2 : ℝ) / 2 - 2) = (ρ * Real.sqrt s)^(n+2) / s^2 := by
      rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hs.le,
        Real.rpow_sub hs, Real.rpow_ofNat, mul_div_assoc]
      congr 3
      push_cast
      ring
    rw [horder, pow_zero, one_mul, hval, hpow, mul_assoc]

end TiltedIsing.Impl.RG.Packet3
