-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitRegularPatchCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortAllocatedMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusPressureCaps
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusRootCaps
import Mathlib.Tactic

/-! # Projected pressure costs on the actual short field endpoints -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer
open scoped Classical ENNReal Topology

/-- The determinant-weighted costs of the short rows admit one activity
on the original torus input carrier, independent of the choice of
regular lift. Two extra slot charges per patch pair pay for
the choices of emitted occurrences. Its rooted bound is uniform in unit twists. -/
theorem physicalFieldRegularShortChartCaps_of_externalInputs
    {Ξ ι : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (weight : ι → LiquidHoneycombWeights)
    {p M G : ℝ} (hp : 0 < p) (hM : 0 ≤ M) (hG : 0 ≤ G)
    (hpressure : ∀ i, p ≤ freeDimerPressure (weight i)) :
    ∃ η v b a : ℝ, 0 < η ∧ 0 < v ∧ 0 < b ∧ 0 < a ∧ a ≤ 1 ∧ η = p/32 ∧
      (4 * (ENNReal.ofReal G * ENNReal.ofReal b / ENNReal.ofReal v) : ℝ≥0∞) ≤ 1/4 ∧
      ∃ (L : ℕ+) (Pmatch : ι → Dimers.PlaneHoneycombMatching),
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N₀ : ℕ,
          ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
            (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
            {T : RGTorusShape} (hT : T ∈ D.tori), N₀ ≤ T.scale →
            ∀ (i : ι) (J : Finset (RGTorusEdgeOrbit T))
              (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
            ∃ A : TorusFirstTreesInput T J → ℝ≥0∞,
              (∀ x, (∑' z, if x ∈ torusFirstTreesInputSupport z then
                A z * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v)
                  (torusFirstTreesInputSupport z) else 0) ≤ ENNReal.ofReal b) ∧
              ∀ (x : TorusFirstTreesInput T J) (P : TorusFirstTreesPlanarInput)
                (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (P.support : Set HexVertex)),
                x.map id Subtype.val = P.project T hi →
                (∀ R, P = .inl R → (rgPlanarPatternSize R : ℝ) <
                  min D.cstar (18*D.shapeConstant)⁻¹ * (T.scale : ℝ)) →
                let patch tag := vacuumPlanarInputPatch L (Pmatch i) tag P
                let det tag := ‖(rgTorusPatchMatrix (vacuumFirstChange_projectPatch T L (Pmatch i) tag P hi)
                    (torusEntropyPatches_actualBerezinPatchKernel T (weight i) y)).det‖
                let coeff tag := vacuumTorusEndpointSplitMass Q hT (weight i) y tag x
                let cost tag := Real.exp (5*η*((patch tag).1 : ℝ)) *
                  (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (patch tag).2.2.Residual)
                let charge := if x.isRight then a else 1
                (∀ tag, coeff tag ≠ 0 → det tag ≠ 0) ∧
                  (∑ tag, ENNReal.ofReal (charge * coeff tag / det tag * cost tag)) ≤ A x := by
  let η := p/32
  let v := p/16
  let H := 1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M)
  let δ := p / (16*(1+Real.log H))
  let K := Real.exp (5*η)*H
  have hη : 0 < η := by dsimp [η]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hH : 1 ≤ H := le_add_of_nonneg_right (by positivity)
  have hδ : 0 < δ := div_pos hp (add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg hH) |> mul_pos (by norm_num))
  have hδlog : δ*(1+Real.log H) = p/16 := by
    unfold δ
    field_simp [ne_of_gt (add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg hH))]
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) hH
  obtain ⟨b,aCap,hb,haCap,hbranch,hroot⟩ :=
    vacuumTreeSplit_torusRootedActivity_eventually_of_packetOneEnvelopes F K (p/2) v G
      hK (by positivity) hv (by dsimp [v]; linarith) hG
  let a := min 1 (aCap/K)
  have hK₀ := zero_lt_one.trans_le hK
  have ha : 0 < a := lt_min one_pos (div_pos haCap hK₀)
  have ha₁ : a ≤ 1 := min_le_left _ _
  have haK : a*K ≤ aCap := (le_div_iff₀ hK₀).mp (min_le_right _ _)
  obtain ⟨L,Pmatch,hpatch⟩ :=
    vacuumRegularProjectedFatPatchGain_eventually_of_externalInputs F hexistence hparity weight hδ
  have heps := (tendsto_order.1 F.epsilon_tendsto_zero).2 (p/32) (by positivity)
  refine ⟨η,v,b,a,hη,hv,hb,ha,ha₁,rfl,hbranch,L,Pmatch,?_⟩
  filter_upwards [hroot,hpatch,heps] with β hroot hpatch heps
  intro D hβ
  obtain ⟨N₀,hroot⟩ := hroot hβ
  refine ⟨N₀,?_⟩
  intro ξ hξ Q T hT hN i J y hy₀ hy₁ hy₂
  let thin (R : RGTorusPattern T) := ENNReal.ofReal ((K * rgFermionThinRate D β)^(2*rgTorusPatternSize R))
  let fat (R : RGTorusPattern T) :=
    if Q.torusFatPart T hT R = 0 then 0 else ENNReal.ofReal (Real.exp (-(p/2)*rgTorusPatternSize R))
  let A : TorusFirstTreesInput T J → ℝ≥0∞ :=
    Sum.elim (fun R => thin R+fat R) (fun _ => ENNReal.ofReal aCap)
  refine ⟨A, hroot ξ hξ Q hT hN thin fat A (fun _ => le_rfl)
    (fun R h => if_pos h) (fun R => by unfold fat; split <;> simp) (fun _ => le_rfl)
    (fun _ => le_rfl), ?_⟩
  have hy (u : Fin 3) : ‖y u‖ = 1 := by
    fin_cases u
    · simp [hy₀]
    · exact hy₁
    · exact hy₂
  obtain ⟨Q',hcoeff⟩ := rgTorusLabelledCoefficient_bounds D β hβ ξ hξ
  have hThin (R : RGTorusPattern T) : Q.torusThinPart T hT R = Q'.torusThinPart T hT R := by
    rw [Q.torus_thin_part_definition T hT R,Q'.torus_thin_part_definition T hT R]
  have hFat (R : RGTorusPattern T) : Q.torusFatPart T hT R = Q'.torusFatPart T hT R := by
    rw [Q.torus_fat_part_definition T hT R,Q'.torus_fat_part_definition T hT R]
  intro x P hi hx hs patch det coeff cost charge
  let part tag := ENNReal.ofReal (charge * coeff tag / det tag * cost tag)
  have hunit : det false = 1 := by
    dsimp only [det]
    rw [vacuumFirstChange_projectPatch_thin_det, norm_one]
  have hcost tag :
      part tag = vacuumTorusReservedEndpointCost (9*η/2) (η/2) M
        (patch tag).1 (Fintype.card (patch tag).2.2.Residual) (charge * coeff tag) (det tag) := by
    unfold part cost vacuumTorusReservedEndpointCost
    have h := Real.exp_add ((9*η/2)*((patch tag).1 : ℝ)) ((η/2)*((patch tag).1 : ℝ))
    rw [show (9*η/2)*((patch tag).1 : ℝ) + η/2*((patch tag).1 : ℝ) =
      5*η*((patch tag).1 : ℝ) by ring] at h
    rw [h, show 4*(1+Real.sqrt M)/(η/2) = 8*(1+Real.sqrt M)/η by ring]
    congr 1
    ring
  change (∀ tag, coeff tag ≠ 0 → det tag ≠ 0) ∧ (∑ tag, part tag) ≤ A x
  rw [Fintype.sum_bool, add_comm]
  rcases P with R | e <;> rcases x with R' | e'
  · let n := rgPlanarPatternSize R
    have hj : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset R : Set HexVertex) := hi
    have hpj : torusFirstTrees_projectPlanarPattern T R hj = R' := (Sum.inl.inj hx).symm
    have hn : rgTorusPatternSize R' = n :=
      (congrArg rgTorusPatternSize hpj).symm.trans (torusFirstStep_projectPlanarPattern_size T R hj)
    have hpatchn tag : (patch tag).1 = n := firstTreeCanonicalInputData_size L (Pmatch i) (R,tag)
    have hbad tag : Fintype.card (patch tag).2.2.Residual ≤ n :=
      (Fintype.card_subtype_le _).trans_eq ((Fintype.card_fin _).trans (hpatchn tag))
    have hc₀ : coeff false ≤ rgFermionThinRate D β^(2*n) := by
      simp only [coeff, vacuumTorusEndpointSplitMass, Bool.false_eq_true, ite_false,
        rgTorusLabelledThinCoefficient, hThin]
      have h := (hcoeff T hT (weight i) y hy R').1
      rw [rgTorusPatternSupport_card, hn] at h
      exact h
    have ht : part false ≤ thin R' := by
      rw [hcost, hunit, show charge = 1 from rfl, one_mul]
      let bad := Fintype.card (patch false).2.2.Residual
      change vacuumTorusReservedEndpointCost _ _ M (patch false).1 bad _ _ ≤ _
      rw [hpatchn false, show thin R' =
        ENNReal.ofReal ((K * rgFermionThinRate D β)^(2*n)) by simp only [thin,hn]]
      have hf := vacuumTorusReservedEndpointCost_thin_le (t := 9*η/2) (M := M)
        (by positivity : 0 < η/2) (by positivity) (Real.exp_nonneg _) (hbad false) hc₀
      dsimp only at hf
      rw [show 9*η/2 + η/2 = 5*η by ring,
        show 4*(1+Real.sqrt M)/(η/2) = 8*(1+Real.sqrt M)/η by ring] at hf
      exact hf
    by_cases hR : Q.torusFatPart T hT R' = 0
    · have hz : coeff true = 0 := by
        simp [coeff, vacuumTorusEndpointSplitMass, rgTorusLabelledFatCoefficient, hR]
      have hpart : part true = 0 := by simp [part,hz]
      refine ⟨?_,?_⟩
      · intro tag htag
        cases tag
        · rw [hunit]; exact one_ne_zero
        · exact False.elim (htag hz)
      · exact add_le_add ht (by simp only [hpart, fat, ite_eq_left hR, le_rfl])
    · have hs' := hs R rfl
      have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have hplaneSize : (n : ℝ) < (18*D.shapeConstant)⁻¹*(T.scale : ℝ) :=
        hs'.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
      have htorusSize : (rgTorusPatternSize R' : ℝ) < D.cstar*(T.scale : ℝ) := by
        rw [hn]
        exact hs'.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
      obtain ⟨hslots,hgain,hdet⟩ := hpatch hβ ξ hξ Q hT R' R hj hpj hplaneSize htorusSize hR i y hy₀ hy₁ hy₂
      have hc₁ : coeff true ≤ Real.exp (2 * D.epsilon β * n) := by
        simp only [coeff, vacuumTorusEndpointSplitMass, ite_true, rgTorusLabelledFatCoefficient, hFat]
        have h := (hcoeff T hT (weight i) y hy R').2
        rw [rgTorusPatternSupport_card, hn, Nat.cast_mul, Nat.cast_ofNat] at h
        exact h.trans_eq (by ring_nf)
      have hfat : part true ≤ fat R' := by
        simp only [fat, if_neg hR, hn]
        rw [hcost, show charge = 1 from rfl, one_mul]
        let bad := Fintype.card (patch true).2.2.Residual
        change vacuumTorusReservedEndpointCost _ _ M (patch true).1 bad _ _ ≤ _
        rw [hpatchn true]
        exact vacuumTorusReservedEndpointCost_fat_le (by positivity : 0 < η/2)
          (norm_nonneg _) hc₁
          ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (sub_le_sub_right (hpressure i) _) hn₀)).trans hgain) hslots
          (by rw [show 4*(1+Real.sqrt M)/(η/2) = 8*(1+Real.sqrt M)/η by ring]
              change 9*η/2 + η/2 + 2*(F.slice β).epsilon β + δ*(1+Real.log H) ≤ p/2
              dsimp only [η]
              linarith only [hδlog,heps,hp])
      refine ⟨?_,add_le_add ht hfat⟩
      intro tag _
      cases tag
      · rw [hunit]; exact one_ne_zero
      · exact norm_ne_zero_iff.mpr hdet
  · cases hx
  · cases hx
  · have hz : coeff true = 0 := rfl
    have hpart : part true = 0 := by simp [part,hz]
    have hfree : part false ≤ ENNReal.ofReal aCap := by
      apply ENNReal.ofReal_le_ofReal
      have hc : coeff false ≤ 1 := rgBerezinEdgeCoefficient_norm_le_one (weight i) y hy T e'.val
      have hbad : Fintype.card (patch false).2.2.Residual ≤ 1 :=
        (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin 1)
      rw [hunit, div_one, show charge = a from rfl]
      let bad := Fintype.card (patch false).2.2.Residual
      change a * coeff false * (Real.exp (5*η*((patch false).1 : ℝ))*H^bad) ≤ _
      have hfreeSize : (patch false).1 = 1 := rfl
      simp only [hfreeSize, Nat.cast_one, mul_one]
      exact (mul_le_mul (mul_le_of_le_one_right ha.le hc)
        (mul_le_mul_of_nonneg_left (by simpa only [pow_one] using pow_le_pow_right₀ hH hbad)
          (Real.exp_nonneg _)) (by positivity) ha.le).trans haK
    refine ⟨?_,?_⟩
    · intro tag htag
      cases tag
      · rw [hunit]; exact one_ne_zero
      · exact False.elim (htag hz)
    · rw [hpart,add_zero]
      exact hfree

end TiltedIsing.Impl.RG.Packet3

