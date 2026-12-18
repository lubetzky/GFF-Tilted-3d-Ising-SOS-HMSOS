-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumNativeDecay
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVNativeBudgets
import TiltedIsing.Impl.RG.TorusFirstStepImageMarkedWeights
import Mathlib.Tactic

/-! # Uniform spatial mass of the two physical vacuum covariances -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped ContDiff

/-- One weighted lattice mass bound for the actual absorbed vacuum
covariances. The weight and the size of the bound are chosen before the
moving member and physical chart, at the common scale.
Corollary 5.35 [`cor:infrared-torus`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalVacuumNativeLatticeRows_weightedMass_of_supportBound
    (B : ℝ) (hB : 0 < B) :
    ∃ cap > 0,
    ∀ (C : FirstStepFamilyConstants) (s : {x : ℝ // 0 < x}), s.val ≤ cap →
    ∃ a M : ℝ, 0 < a ∧ 0 < M ∧
    ∀ (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily)
      (z : DressedSourceParameter F.s₀.val F.bStar) (O : AdaptedInfraredCutoffData)
      (K : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C),
      F.source.chart = kasteleynFamilyChart w →
      firstStepFamilyMovingSupportConstant F.source ≤ B → F.s₀ = s →
      S2PhysicalChart F z O →
      (∀ x, K.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x) →
      ∀ j : Fin 2,
        let row (x : HexCoord) := firstIntegrationSpatialWeight a x * ‖physicalVacuumNativeLatticeRow F z O j x‖
        Summable row ∧ (∑' x, row x) ≤ M := by
  obtain ⟨I, M₁, S, _, _, E, Q, hI, hM₁, hS, _, _, hE, hQ, hcharts⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound B hB
  let capD := (1/8 : ℝ) / ((4*E)*(2*I)^2)
  let capJ := (1/16 : ℝ) / (1+4*I)
  let cap := min (min S 1) (min capD capJ)
  have hcap : 0 < cap := lt_min (lt_min hS one_pos) (lt_min (by dsimp [capD]; positivity)
    (by dsimp [capJ]; positivity))
  refine ⟨cap,hcap,?_⟩
  intro C s hs
  let X := {x : (w : LiquidHoneycombWeights) ×
      (F : DressedDispersionSourceFastFamily) ×
      DressedSourceParameter F.s₀.val F.bStar × AdaptedInfraredCutoffData //
      x.2.1.source.chart = kasteleynFamilyChart x.1 ∧
      firstStepFamilyMovingSupportConstant x.2.1.source ≤ B ∧
      x.2.1.s₀ = s ∧ S2PhysicalChart x.2.1 x.2.2.1 x.2.2.2}
  let O (i : X) := i.val.2.2.2
  let P (i : X) := sourceFastSetup i.val.2.1 i.val.2.2.1
  have hO (i : X) : S2PhysicalChart i.val.2.1 i.val.2.2.1 (O i) := i.property.2.2.2
  have hscale (i : X) : (O i).shell.dStar = s := (hO i).1.trans i.property.2.2.1
  have hscale' (i : X) : infraredScale (O i).shell 0 = s.val := by
    simp [infraredScale,hscale i]
  have hbase (i : X) := hcharts i.val.1 i.val.2.1 i.property.1 i.property.2.1
    (by rw [i.property.2.2.1]; exact hs.trans ((min_le_left _ _).trans (min_le_left _ _)))
    i.val.2.2.1 (O i) (hO i)
  have hi (i : X) : ‖(O i).A.symm.toContinuousLinearMap‖ ≤ I := (hbase i).1
  have hm (i : X) : ‖(O i).A.toContinuousLinearMap‖ ≤ M₁ := (hbase i).2.1
  have hD (i : X) (n : ℕ) (q : ℝ × ℝ) := (hbase i).2.2.1 n q
  have h2 (i : X) (q : ℝ × ℝ) : ‖iteratedFDeriv ℝ 2 (O i).shell.D q‖ ≤ 4*E := by
    have h := hD i 0 q
    norm_num at h ⊢
    linarith
  have hsmall (i : X) : (O i).shell.dStar.val ≤ 1 ∧
      (4*E) * (2*I)^2 * (O i).shell.dStar.val ≤ 1/8 ∧
      (1+4*I) * (O i).shell.dStar.val ≤ 1/16 := by
    rw [hscale i]
    refine ⟨hs.trans ((min_le_left _ _).trans (min_le_right _ _)), ?_, ?_⟩
    · exact (le_div_iff₀' (by positivity : 0 < (4*E)*(2*I)^2)).mp
        (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (le_div_iff₀' (by positivity : 0 < 1+4*I)).mp
        (hs.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hP (i : X) : (P i).s0 = (O i).shell.dStar := (hO i).1.symm
  have hy (i : X) : physicalChartParameterNorm (P i).y ≤ (O i).shell.dStar.val := by
    rw [congrArg Subtype.val (hO i).1]
    exact i.val.2.2.1.property.trans (mul_le_of_le_one_left i.val.2.1.s₀.property.le
      (i.val.2.1.bStar_small.trans (dressedSourceFastScale_spec i.val.2.1.source).2.2.2.2))
  have hχ (i : X) : (O i).shell.chi = honeycombShellCutoff := by
    rw [funext (hO i).2.2.2.2.2]
    change i.val.2.1.source.chart.chi = _
    rw [i.property.1]
    rfl
  have hseam (i : X) : Real.sqrt 2 * (infraredScale (O i).shell 0 * (2*I)) < Real.pi := by
    rw [hscale', ← hscale i]
    have hsq : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    have hnn : 0 ≤ (O i).shell.dStar.val * (2*I) :=
      mul_nonneg (O i).shell.dStar.property.le (mul_nonneg (by norm_num) hI.le)
    have hq := mul_le_mul_of_nonneg_right hsq hnn
    nlinarith [Real.pi_gt_three, (hsmall i).2.2, (O i).shell.dStar.property]
  have hctrl (i : X) (j w : Fin 2) :=
    physicalTorusUVLocalCorrection_control_of_chartBounds (P i) (O i) (hP i) (hy i)
      I (4*E) hI (by positivity) (hi i) (h2 i) (hsmall i).2.1 (hsmall i).2.2 j w
  have hloc (j : Fin 2) : ∃ L a : ℝ, 0 < L ∧ 0 < a ∧ ∀ i w,
      let g (x : HexCoord) := shellInverseFourierInterpolation (physicalTorusUVLocalCorrection (P i) (O i) j w)
        (x.1,x.2)
      let row (x : HexCoord) := firstIntegrationSpatialWeight a x * ‖g x‖
      Summable row ∧ (∑' x, row x) ≤ L / s.val := by
    obtain ⟨A,R,hA,hR,hjet⟩ :=
      physicalTorusUVLocalCorrection_uniformJets_of_scaledHigherDerivatives O P honeycombShellCutoff
        honeycombShellCutoff_gevreyTwo hχ honeycombShellCutoff_zero hI hM₁ hE hQ hi hm hP hy hsmall hD j
    obtain ⟨L,a,hL,ha,hlattice⟩ :=
      physicalVacuumLocalCorrection_latticeData_of_rescaledJets O P j I A R hI hA hR hi
        (fun i => by simpa [infraredScale] using (hsmall i).1) hseam
        (fun i w => ⟨(hctrl i j w).1, fun q hq => by
          simpa only [hscale' i,hscale i] using ((hctrl i j w).2.1 hq).2⟩) hjet
    refine ⟨L,a * Real.sqrt s.val,hL,mul_pos ha (Real.sqrt_pos.mpr s.property),fun i w => ?_⟩
    have h := (hlattice i w).2.2.2.2
    dsimp only at h
    rw [hscale' i] at h
    simpa only [firstIntegrationSpatialWeight, Real.sqrt_mul s.property.le, mul_assoc] using h
  obtain ⟨L₀,a₀,hL₀,ha₀,h₀⟩ := hloc 0
  obtain ⟨L₁,a₁,hL₁,ha₁,h₁⟩ := hloc 1
  let a := min C.rowExponent (min a₀ a₁)
  let L := max L₀ L₁
  let M := C.rowMass + 2*(L / s.val)
  have ha : 0 < a := lt_min C.rowExponent_pos (lt_min ha₀ ha₁)
  have hL : 0 < L := hL₀.trans_le (le_max_left _ _)
  refine ⟨a,M,ha,add_pos C.rowMass_pos (mul_pos (by norm_num) (div_pos hL s.property)),?_⟩
  intro w F z O' K hw hsupport hFs hchart hfast j row
  let i : X := ⟨⟨w,F,z,O'⟩,hw,hsupport,hFs,hchart⟩
  have hmono {G : HexCoord → ℂ} {b N : ℝ} (hab : a ≤ b)
      (hG : Summable (fun x => firstIntegrationSpatialWeight b x * ‖G x‖))
      (hN : (∑' x, firstIntegrationSpatialWeight b x * ‖G x‖) ≤ N) :
      Summable (fun x => firstIntegrationSpatialWeight a x * ‖G x‖) ∧
        (∑' x, firstIntegrationSpatialWeight a x * ‖G x‖) ≤ N := by
    have hle (x : HexCoord) :
        firstIntegrationSpatialWeight a x * ‖G x‖ ≤ firstIntegrationSpatialWeight b x * ‖G x‖ :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _))) (norm_nonneg _)
    have h := hG.of_nonneg_of_le (fun _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hle
    exact ⟨h,(h.tsum_le_tsum hle hG).trans hN⟩
  have hfast' := hmono (min_le_left _ _) (K.fastSpatialWeightedMass z).1 (K.fastSpatialWeightedMass z).2
  simp_rw [hfast] at hfast'
  let g (w : Fin 2) (x : HexCoord) :=
    shellInverseFourierInterpolation (physicalTorusUVLocalCorrection (P i) (O i) j w) (x.1,x.2)
  have hloc' (w : Fin 2) : Summable (fun x => firstIntegrationSpatialWeight a x * ‖g w x‖) ∧
      (∑' x, firstIntegrationSpatialWeight a x * ‖g w x‖) ≤ L/s.val := by
    fin_cases j
    · exact hmono ((min_le_right _ _).trans (min_le_left _ _)) (h₀ i w).1
        ((h₀ i w).2.trans (div_le_div_of_nonneg_right (le_max_left _ _) s.property.le))
    · exact hmono ((min_le_right _ _).trans (min_le_right _ _)) (h₁ i w).1
        ((h₁ i w).2.trans (div_le_div_of_nonneg_right (le_max_right _ _) s.property.le))
  let major (x : HexCoord) := firstIntegrationSpatialWeight a x * ‖dressedSourceFastSpatialMatrixElement F z x‖ +
    ∑ w : Fin 2, firstIntegrationSpatialWeight a x * ‖g w x‖
  have hmaj : Summable major := hfast'.1.add (summable_sum fun w _ => (hloc' w).1)
  have hle (x : HexCoord) : row x ≤ major x := by
    unfold row physicalVacuumNativeLatticeRow major
    rw [← Finset.mul_sum, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    apply (norm_add_le _ _).trans
    apply add_le_add_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_))
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  have hr : Summable row := hmaj.of_nonneg_of_le (fun _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hle
  refine ⟨hr,(hr.tsum_le_tsum hle hmaj).trans ?_⟩
  unfold major M
  rw [hfast'.1.tsum_add (summable_sum fun w _ => (hloc' w).1),
    Summable.tsum_finsetSum (fun w _ => (hloc' w).1)]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2))) (fun w _ => (hloc' w).2)
  exact add_le_add hfast'.2 (hsum.trans_eq (by simp [two_mul]))

/-- The changed image of one entry on a short common lift costs a winding
factor before the Gram estimate. The prefactor is common to the moving
charts and both absorbed cutoffs. The short-lift test is on the physical
lifted displacement between its slots. -/
theorem physicalVacuumNativeEntry_winding_of_supportBound
    (B H : ℝ) (hB : 0 < B) (hH : 0 < H) :
    ∃ cap > 0,
    ∀ (C : FirstStepFamilyConstants) (s : {x : ℝ // 0 < x}), s.val ≤ cap →
    ∃ M c : ℝ, 0 < M ∧ 0 < c ∧
    ∀ {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ), D.shapeConstant ≤ H →
    ∀ (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily)
      (z : DressedSourceParameter F.s₀.val F.bStar) (O : AdaptedInfraredCutoffData)
      (K : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C),
      F.source.chart = kasteleynFamilyChart w →
      firstStepFamilyMovingSupportConstant F.source ≤ B → F.s₀ = s →
      S2PhysicalChart F z O →
      (∀ x, K.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x) →
      ∀ (T : RGTorusShape) (_hT : T ∈ D.tori) (y : Fin 3 → ℂ)
        (S : LastModeMovingCoordinates T y) (hS : S.family = F),
      (hS ▸ S.member : DressedSourceParameter F.s₀.val F.bStar) = z →
      ∀ (j : Fin 2) (p q : HexCoord),
      (let d := torusFirstStepModeCoordinates p - torusFirstStepModeCoordinates q
       momentumNorm (d.1,d.2) ≤ (T.scale : ℝ)/(24*H)) →
      let row (γ : {γ : torusFirstStepModePeriodLattice T // γ ≠ 0}) :=
        ‖physicalVacuumNativeSiteImage S O j p q γ.val‖
      Summable row ∧ (∑' γ, row γ) ≤ M * Real.exp (-c * Real.sqrt ((T.scale : ℝ)*(s.val/2))) := by
  obtain ⟨cap,hcap,hMass⟩ := physicalVacuumNativeLatticeRows_weightedMass_of_supportBound B hB
  refine ⟨cap,hcap,?_⟩
  intro C s hs
  obtain ⟨a,M,ha,hM,hmass⟩ := hMass C s hs
  let c := a * Real.sqrt ((1/(8*H))/(s.val/2))
  have hspos : 0 < s.val := s.property
  have hc : 0 < c := mul_pos ha (Real.sqrt_pos.mpr (by positivity))
  refine ⟨M,c,hM,hc,?_⟩
  intro Ξ hΞ D hD w F z O K hw hsup hFs hO hK T hT y S hS hz j p q hshort row
  subst F
  subst z
  let L := (T.scale : ℝ)/(8*H)
  have hperiod (γ : torusFirstStepModePeriodLattice T) (hγ : γ ≠ 0) :
      (T.scale : ℝ)/(24*H) + L ≤ momentumNorm (γ.val.1, γ.val.2) := by
    have h := torusFirstStep_modeSystole D hT γ hγ
    refine (le_of_eq ?_).trans ((div_le_div_of_nonneg_left (by positivity)
      (mul_pos (by norm_num) D.shapeConstant_pos) (mul_le_mul_of_nonneg_left hD (by norm_num))).trans h)
    unfold L
    field_simp
    ring
  obtain ⟨hSumm,hBound⟩ := hmass w S.family S.member O K hw hsup hFs hO hK j
  obtain ⟨hr,h⟩ := physicalVacuumNativeSiteImage_mass_le_of_shortLift S O j p q ha.le hperiod hshort hSumm
  refine ⟨hr,h.trans ?_⟩
  have he : Real.sqrt L = Real.sqrt ((1/(8*H))/(s.val/2)) * Real.sqrt ((T.scale : ℝ)*(s.val/2)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    dsimp [L]
    field_simp [hspos.ne',hH.ne']
  rw [he, show -a * (Real.sqrt ((1/(8*H))/(s.val/2)) * Real.sqrt ((T.scale : ℝ)*(s.val/2))) =
    -c * Real.sqrt ((T.scale : ℝ)*(s.val/2)) by unfold c; ring, mul_comm M]
  exact mul_le_mul_of_nonneg_left hBound (Real.exp_nonneg _)

end TiltedIsing.Impl.RG.Packet3

