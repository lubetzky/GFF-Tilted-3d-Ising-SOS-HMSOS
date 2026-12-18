-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarRow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartSmoothColour
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarRowMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartCovarianceMass

/-! # The bare planar chart in its two flavour slots per emitter -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => HexCoord ⧸ Γ[T]

/-- The smooth wave receives into the two flavours of its original colour. -/
theorem physicalFieldBarePlanarSmoothWave_readout_eq_zero_of_not_slot
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (p : HexVertex) (l : Fin 4) (x : HexCoord ⧸ torusFirstStepModePeriodLattice T)
    (hl : l ∉ Set.range (physicalT3UVSlotLabels (if p.2 then 0 else 1))) :
    physicalT3AssignedSiteReadout G (physicalFieldBarePlanarSmoothWave G S O p) l x = 0 := by
  let L := physicalT3UVSlotLabels (if p.2 then 0 else 1)
  let z : HexCoord ⧸ torusFirstStepModePeriodLattice T := torusFirstStepModeCoordinates p.1
  let A := movingNativeChart O
  let μ (i : Fin G.modes) := (adaptedInfraredCutoff O 0 (physicalT3NativeMomentum G A i) : ℂ) *
    (physicalTorusUVJetFactor G S O 0 i)⁻¹
  let R w := physicalTorusFieldDiagonalScaling μ
    (physicalT3SiteGenerator G A ((L w, JetMultiIndex.zero), z))
  let c := physicalFieldBarePlanarSiteUnit G p
  have hL (w : Fin 2) : L w = if p.2 then jetWhiteLabel w else jetBlackLabel w := by
    cases hp : p.2 <;> simp [L, hp, physicalT3UVSlotLabels]
  have hWave : physicalFieldBarePlanarSmoothWave G S O p = c • ∑ w, R w := by
    simpa only [R, hL] using physicalFieldBarePlanarSmoothWave_eq_receiving G S O p
  rw [hWave, Finset.smul_sum, physicalT3AssignedSiteReadout_sum_smul]
  apply Finset.sum_eq_zero
  intro w _
  have hne : l ≠ L w := fun h => hl ⟨w, h.symm⟩
  simp only [R, physicalT3_uvSmoothSiteReadout_eq_fourier, ite_eq_right hne, mul_zero]

/-- Pack the original bare planar chart using only the admissible flavour
slots at each emitter. This leaves the emitter order, scalar and degree
factorial intact for the signed Wick reindexing. -/
theorem physicalFieldBarePlanarSmoothChart_eq_slottedWord
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {r m l n : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (owner : Fin (m+1) → Fin (r+1))
    (u : VacuumPlanarTuple T e owner) (h : UVPlaneFastTupleHistory u.val.1)
    (hn : n+2 = h.degree) (src : Fin l → HexCoord ⧸ torusFirstStepModePeriodLattice T)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) :
    let Γ := torusFirstStepModePeriodLattice T
    let b := physicalFieldBarePlanarBBFFactor D β ξ w G S O e owner u h
    let p i := (h.emitter (Fin.cast hn i)).2
    let v i := physicalFieldBarePlanarSmoothWave G S O (p i)
    let label i := physicalT3UVSlotLabels (if (p i).2 then 0 else 1)
    physicalFieldBarePlanarSmoothChart D β ξ w G S O e owner u h hn src κ ρ s hρ hs =
      sourcedJetChartOfDegree Γ src 2 κ ρ s hρ hs n
        (fun a x => ((n+2).factorial : ℂ) *
          Function.extend (fun (τ : Fin (n+2) → Fin 2) i => (label i (τ i), JetMultiIndex.zero))
            (fun τ => b * ∏ i, physicalT3AssignedSiteReadout G (v i) (label i (τ i)) (x i))
            (fun _ => 0) a) := by
  classical
  intro Γ b p v label
  let L (τ : Fin (n+2) → Fin 4) : Fin (n+2) → JetLeg := fun i => (τ i, JetMultiIndex.zero)
  let K (τ : Fin (n+2) → Fin 2) : Fin (n+2) → JetLeg := fun i =>
    (label i (τ i), JetMultiIndex.zero)
  have hL : Function.Injective L := fun _ _ h => funext fun i => congrArg Prod.fst (congrFun h i)
  have hK : Function.Injective K := fun _ _ h => funext fun i =>
    (label i).injective (congrArg Prod.fst (congrFun h i))
  let F (a : Fin (n+2) → JetLeg) (x : Fin (n+2) → HexCoord ⧸ Γ) :=
    ((n+2).factorial : ℂ) * Function.extend L
      (fun τ => b * ∏ i, physicalT3AssignedSiteReadout G (v i) (τ i) (x i)) (fun _ => 0) a
  let P (a : Fin (n+2) → JetLeg) (x : Fin (n+2) → HexCoord ⧸ Γ) :=
    ((n+2).factorial : ℂ) * Function.extend K
      (fun τ => b * ∏ i, physicalT3AssignedSiteReadout G (v i) (label i (τ i)) (x i)) (fun _ => 0) a
  change sourcedJetChartOfDegree Γ src 2 κ ρ s hρ hs n F =
    sourcedJetChartOfDegree Γ src 2 κ ρ s hρ hs n P
  congr 1
  funext a x
  change ((n+2).factorial : ℂ) * Function.extend L
    (fun τ => b * ∏ i, physicalT3AssignedSiteReadout G (v i) (τ i) (x i)) (fun _ => 0) a =
    ((n+2).factorial : ℂ) * Function.extend K
      (fun τ => b * ∏ i, physicalT3AssignedSiteReadout G (v i) (label i (τ i)) (x i))
      (fun _ => 0) a
  congr 1
  by_cases ha : ∃ τ, L τ = a
  · obtain ⟨τ, rfl⟩ := ha
    rw [hL.extend_apply]
    by_cases hc : ∀ i, τ i ∈ Set.range (label i)
    · let q i := (hc i).choose
      have hq (i : Fin (n+2)) : label i (q i) = τ i := (hc i).choose_spec
      rw [show L τ = K q from funext fun i => Prod.ext (hq i).symm rfl, hK.extend_apply]
      simp only [hq]
    · obtain ⟨i, hi⟩ := not_forall.mp hc
      have hno : ¬ ∃ q, K q = L τ := fun ⟨q, hq⟩ =>
        hi ⟨q i, congrArg Prod.fst (congrFun hq i)⟩
      rw [Function.extend_apply' _ _ _ hno]
      have hz := physicalFieldBarePlanarSmoothWave_readout_eq_zero_of_not_slot G S O
        (p i) (τ i) (x i) hi
      change physicalT3AssignedSiteReadout G (v i) (τ i) (x i) = 0 at hz
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]
  · have hno : ¬ ∃ q, K q = a := fun ⟨q, hq⟩ => ha ⟨fun i => label i (q i), hq⟩
    rw [Function.extend_apply' _ _ _ ha, Function.extend_apply' _ _ _ hno]

/-- At the bare planar receiving slots, a signed scalar telescope
spends one sampled receiving mass per slot. The bare balanced word
cancels the one-site normalization factors. -/
theorem physicalFieldBarePlanarSmoothChart_sub_norm_of_scalarChanges
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O)
    {r m l n : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (owner : Fin (m+1) → Fin (r+1))
    (u : VacuumPlanarTuple T e owner) (h : UVPlaneFastTupleHistory u.val.1)
    (hn : n+2 = h.degree) (b : ℂ) (src : Fin l → Q[T]) {κ ρ s L : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    let a := κ * Real.sqrt s
    let g (f : Fin 2) (k : ℝ × ℝ) :=
      let q := physicalTorusChartDifference k (O.shell.p f)
      (adaptedInfraredCutoff O 0 q : ℂ) /
        (1 + physicalT3NativeUVJetCorrection O (sourceFastSetup S.family S.member) f q)
    (∀ f, firstStepTorusWeightedNorm Γ[T] a (torusFirstStepMovingPeriodicRow T G.twist (g f)) ≤ L) →
    let z (i : Fin (n+2)) : Q[T] := torusFirstStepModeCoordinates (h.emitter (Fin.cast hn i)).2.1
    let c := physicalFieldBarePlanarBBFFactor D β ξ w G S O e owner u h
    let p i := (h.emitter (Fin.cast hn i)).2
    let label i := physicalT3UVSlotLabels (if (p i).2 then 0 else 1)
    let recv i := physicalT3AssignedSiteReadout G (physicalFieldBarePlanarSmoothWave G S O (p i))
    let row := sourcedJetChartOfDegree Γ[T] src 2 κ ρ s hρ hs n
      (fun j x => ((n+2).factorial : ℂ) *
        Function.extend (fun (τ : Fin (n+2) → Fin 2) i => (label i (τ i), JetMultiIndex.zero))
          (fun τ => b * ∏ i, recv i (label i (τ i)) (x i)) (fun _ => 0) j)
    ∀ {I : Type*} (mark : I → ℂ), Summable (fun i => ‖mark i‖) → HasSum mark (b - c) →
      ‖row - physicalFieldBarePlanarSmoothChart D β ξ w G S O e owner u h hn src κ ρ s hρ hs‖ ≤
        Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim src z))) *
          (∑' i, ‖mark i‖) * (2 * L * ρ * Real.sqrt s)^(n+2) / s^2 := by
  intro a g hg z c p label recv row I mark hAbs hSum
  let M i (l : Fin 4) := firstStepTorusWeightedNorm Γ[T] a (fun x => recv i l (x + z i))
  have hM i l : 0 ≤ M i l := Finset.sum_nonneg fun _ _ => by positivity
  have hSlot (i : Fin (n+2)) :
      (∑ j : Fin 2, M i (label i j)) ≤ ‖physicalFieldBarePlanarSiteUnit G (p i)‖ * (2 * L) := by
    calc
      _ = ∑ j ∈ Finset.univ.map (label i), M i j := by rw [Finset.sum_map]
      _ ≤ ∑ j : Fin 4, M i j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hM i j)
      _ ≤ _ := by
        have hr := physicalFieldBarePlanarSmoothWave_weightedMass G S O hO (p i) a
        change (∑ j : Fin 4, M i j) = _ at hr
        rw [hr]
        exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun f _ => hg f).trans_eq (by simp))
          (norm_nonneg _)
  have hProd : (∏ i, ∑ j : Fin 2, M i (label i j)) ≤ (2 * L)^(n+2) := by
    have hUnit : (∏ i : Fin (n+2), ‖physicalFieldBarePlanarSiteUnit G (p i)‖) = 1 :=
      ((finCongr hn).prod_comp (fun i => ‖physicalFieldBarePlanarSiteUnit G (h.emitter i).2‖)).trans
        (physicalFieldBarePlanarSiteUnit_prod_norm G h)
    refine (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun j _ => hM i (label i j))
      (fun i _ => hSlot i)).trans_eq ?_
    rw [Finset.prod_mul_distrib, hUnit, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hNorm := physicalT3_uvSlottedScalar_sub_norm_of_sameReadout Γ[T] src z hκ hρ hs label
    (fun i j x => recv i (label i j) (x + z i)) b c
  simp only [sub_add_cancel] at hNorm
  rw [physicalFieldBarePlanarSmoothChart_eq_slottedWord]
  change ‖row - _‖ ≤ _
  have hScalar : ‖b-c‖ ≤ ∑' i, ‖mark i‖ := hSum.tsum_eq ▸ norm_tsum_le_tsum_norm hAbs
  let W := Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim src z)))
  let R := (ρ * Real.sqrt s)^(n+2) / s^2
  change ‖row - _‖ ≤ W * ‖b-c‖ * R * (∏ i, ∑ j : Fin 2, M i (label i j)) at hNorm
  calc
    _ ≤ W * ‖b-c‖ * R * (∏ i, ∑ j : Fin 2, M i (label i j)) := hNorm
    _ ≤ W * (∑' i, ‖mark i‖) * R * (2 * L)^(n+2) := by
      gcongr
      exact Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun j _ => hM i (label i j)
    _ = _ := by
      dsimp only [R]
      rw [show (2 * L * ρ * Real.sqrt s) = (2 * L) * (ρ * Real.sqrt s) by ring, mul_pow]
      ring

end TiltedIsing.Impl.RG.Packet3
