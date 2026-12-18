-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMixedPositiveOrders
public import TiltedIsing.Impl.RG.RouteBReferenceMatchedPositiveFibre
import TiltedIsing.Impl.Reference.W4MarkedWickSmall
import Mathlib.Tactic

/-! # Sampled diagonal fibres in native rooted coordinates -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem restrictedWord_steiner_lt_top {f : ℕ} (hf : 0 < f) (m : Fin 2)
    (κ R : ℝ) (hκ : 0 ≤ κ) (c : ℂ)
    (μ : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ)
    (hμ : (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂μ.variation) < ⊤) :
    (∫⁻ x, referencePlanar_steinerWeight κ (R • x)
      ∂(c • μ.map (fermionRestrict f m.val)).variation) < ⊤ := by
  fin_cases m
  · change (∫⁻ x, referencePlanar_steinerWeight κ (R • x)
        ∂(c • μ.map (fermionRestrict f 0)).variation) < ⊤
    rw [VectorMeasure.map_fermionRestrict_zero, VectorMeasure.variation_smul, lintegral_smul_measure]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hμ
  · rw [← VectorMeasure.map_smul]
    exact steinerMass_map_fermionRestrict_lt_top hf κ hκ R c μ hμ

/-- Apply the sampled Wick-fibre identity with one source in the root
slot and the common ordinary inputs in their native order. -/
theorem routeB_rootedPositiveFibre_hasSum_of_matchedRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b)
    (g : ℂ) (j r : ℕ) (hr : 0 < r) (t : Fin 2)
    {I : Fin 2 → Type} [∀ m, Countable (I m)]
    (L : NativePositionWordLabels I) (U : NativePositionWords L) (a : I 1 → ℂ) :
    let D := packet7C3SelectedChart P i
    let m (v : Fin (r+1)) := nativePositionTupleSector 1 v
    let deg (v : Fin (r+1)) := L.degree (m v)
    let col (v : Fin (r+1)) := L.colors (m v)
    let dirs (v : Fin (r+1)) := L.directions (m v)
    let weight : ∀ v : Fin (r+1), I (m v) → ℂ :=
      Fin.cases a (fun _ _ => 1)
    let d (v : Fin (r+1)) : ℂ := if v = 0 then (nativeDivisor D g j)⁻¹ else 1
    let V (v : Fin (r+1)) (l : I (m v)) :=
      (weight v l * d v^(deg v l / 2)) • (U (m v) l).map (fermionRestrict (deg v l) (m v).val)
    let z := nativeStepRatio D g
    let G := sourceRGShellPairing D (criticalComplexShells D z true j)
    let α : Fin 2 → Fin 4 := ![jetBlackLabel t, jetWhiteLabel t]
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D t)
    let amp : ℂ := (Real.sqrt ((packet7InitialRadius D / 2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    ‖z j‖ ≤ 1/2 → nativeDivisor D g (j+1) ≠ 0 →
    ∀ {κ ρ σ c₁ cΓ : ℝ} (_S : JetKernelTreeShellControl G κ σ c₁ cΓ) (J B : JetKernel D.shell.p),
      let Jv := markedKernel J B r
      0 < κ → 0 < ρ → (∀ v, (Jv v).FiniteAt κ ρ σ) →
      (∀ v, (Jv v).ExactMomentumSupport (jetEnlargedSamplingRadius D j)) →
      (∀ v, (Jv v).ReferenceFlavorNeutral) →
      (∀ v, PlaneLeafSymbolInv D (deg v) (col v) (dirs v) (V v) j
        (fun f => (packet7C3SeedPhysicalFactor D f : ℂ)) (Jv v)) →
      (∀ v, PlaneLabelSizeData D (deg v) (dirs v) (V v) (2 * infraredScale D.shell j)) →
      (∀ v l, PlaneFlavourNeutral D (col v l) ∨ V v l = 0) →
      (∀ m l k, (L.directions m l k).length ≤ 2) →
      ∀ η : ℝ, 0 < η →
      (∀ m l, (∫⁻ x, referencePlanar_steinerWeight η (((2 : ℝ)^j)⁻¹ • x)
        ∂(U m l).variation) < ⊤) →
      Summable (fun p => routeBRootedPositiveTest L U D g w j r amp (fun x => ‖a p.1 * x‖) p) →
      HasSum (fun p => (-(nativeDivisor D g (j+1) * a p.1)) *
        routeBRootedPositiveTest L U D g w j r amp id p)
        ((r.factorial : ℂ)⁻¹ * wickFibreValue G (markedKernel J B) α 0 r) := by
  classical
  intro D m deg col dirs weight d V z G α w amp hz hdiv κ ρ σ c₁ cΓ S J B Jv
    hκ hρ hJ hSupp hNeu hLeaf hSize hFlavor hDirs η hη hSpatial hMass
  obtain ⟨κ₀, hκ₀, hint⟩ := planeHintAtDep_of_spatialMass P
  obtain ⟨κ₁, hκ₁, history⟩ := selectedPositionPlaneRetainedSubset_historyMass_of_inputMass P
  let κ' := min η (min κ₀ κ₁)
  let R := ((2 : ℝ)^j)⁻¹
  have hκ' : 0 ≤ κ' := (lt_min hη (lt_min hκ₀ hκ₁)).le
  have hRaw (v : Fin (r+1)) (l : I (m v)) :
      (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂(U (m v) l).variation) < ⊤ := by
    let _ : Nonempty (Fin (deg v l) ⊕ Fin (m v).val) := ⟨.inl ⟨0, L.positive (m v) l⟩⟩
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter η κ' (min_le_left ..)
        (R • x)).trans_lt (hSpatial (m v) l)
  have hRestricted (v : Fin (r+1)) (l : I (m v)) :
      (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂(V v l).variation) < ⊤ :=
    restrictedWord_steiner_lt_top (L.positive (m v) l) (m v) κ' R hκ'
      (weight v l * d v^(deg v l / 2)) (U (m v) l) (hRaw v l)
  let _ (v : Fin (r+1)) (l : I (m v)) : IsFiniteMeasure (V v l).variation :=
    complexMeasure_isFiniteMeasure_variation _
  have hHint : PlaneHintAtDep P i j deg col dirs V g 0 0 1 :=
    hint i g j hz κ' hκ' ((min_le_right ..).trans (min_le_left ..)) deg col dirs V
      (fun v l => L.positive (m v) l) (fun v => hDirs (m v)) hRestricted 0 0 1
  have hHistory (l : NativePositionShellTuple I 1 r) (K : {K : NativePositionRetainedSubset
        (fun v => deg v (l v)) (fun v => col v (l v)) // 0 < K.pairs}) :
      PlaneHistoryMass D g j K.val 0 (fun v => dirs v (l v)) (fun v => U (m v) (l v)) 1 := by
    let _ (v : Fin (r+1)) : IsFiniteMeasure (U (m v) (l v)).variation :=
      complexMeasure_isFiniteMeasure_variation _
    exact history i g j hz κ' hκ' ((min_le_right ..).trans (min_le_right ..)) K.val 0
      (fun v => dirs v (l v)) (fun v => hDirs (m v) (l v))
      (fun v => ⟨.inl ⟨0, L.positive (m v) (l v)⟩⟩) (fun v => U (m v) (l v)) 1
      (fun v => hRaw v (l v))
  have hWeight (v : Fin (r+1)) (l : I (m v)) (hv : v ≠ 0) : weight v l = 1 := by
    refine Fin.cases (motive := fun v => ∀ l : I (m v), v ≠ 0 → weight v l = 1)
      (fun _ h => (h rfl).elim) (fun _ _ _ => rfl) v l hv
  have hDegree (v : Fin (r+1)) (l : I (m v)) : 2 ≤ deg v l := by
    obtain ⟨n, hn⟩ := L.even (m v) l
    have hp := L.positive (m v) l
    change 2 ≤ L.degree (m v) l
    omega
  have hScale (v : Fin (r+1)) :
      d v = if m v = 0 then 1 else (nativeDivisor D g j)⁻¹ := by
    refine Fin.cases (motive := fun v => d v = if m v = 0 then 1 else (nativeDivisor D g j)⁻¹)
      ?_ (fun v => ?_) v
    · simp [d, m, nativePositionTupleSector]
    · simp [d, m, nativePositionTupleSector]
  have hScaleFun : (fun v : Fin (r+1) => if v = 0 then (nativeDivisor D g j)⁻¹ else 1) =
      (fun v => if nativePositionTupleSector 1 v = 0 then 1 else (nativeDivisor D g j)⁻¹) :=
    funext hScale
  let E := nativePositionRootedTupleEquiv (I := I) 1 r
  have hMass' := E.symm.summable_iff.mpr hMass
  have H := routeB_wickFibreValue_positive_hasSum_signedProbes_of_matchedRows
    P i g j r hr t deg col dirs (fun v => (m v).val) (nativePositionTupleSource (m := 1) (r := r))
    (fun v => U (m v)) weight hWeight hz hdiv S J B hκ hρ hJ hSupp hNeu hDegree
    (fun v l => L.even (m v) l) hLeaf hSize hFlavor hHint hHistory
  have hUniv {T : Type} (F₁ F₂ : Fintype T) :
      @Finset.univ T F₁ = @Finset.univ T F₂ :=
    congrArg (fun F : Fintype T => @Finset.univ T F) (Subsingleton.elim F₁ F₂)
  have hAbs := H (by
    refine hMass'.congr fun l => ?_
    obtain ⟨p, rfl⟩ := E.surjective l
    simp only [Function.comp_apply, E.symm_apply_apply, routeBRootedPositiveTest, ← hScaleFun]
    exact Finset.sum_congr (M := ℝ) (hUniv _ _) (fun _ _ => rfl))
  refine (E.hasSum_iff.mpr hAbs).congr_fun fun p => ?_
  have hMul (x y z : ℂ) : -(x * (y * z)) = -(x * y) * z := by rw [neg_mul, mul_assoc]
  simp only [Function.comp_apply, routeBRootedPositiveTest, id_eq, hMul, ← hScaleFun]
  congr 1
  exact Finset.sum_congr (hUniv _ _) (fun _ _ => rfl)

end TiltedIsing.Impl.Reference.Packet7R1
