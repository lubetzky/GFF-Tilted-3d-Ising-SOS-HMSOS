-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowFirstKineticComparison
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySeedCutoff
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryRatioCutoff
import all TiltedIsing.Impl.Reference.SelectedUVStart
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftPrice
import TiltedIsing.Impl.RG.MovingFirstIntegrationTermContinuity
import all TiltedIsing.Impl.RG.SelectedFiniteWindowSuccessorKinetic
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import all TiltedIsing.Impl.Reference.ReceivingContractions

/-! # Fixed-auxiliary-period cutoff limits of the prepared kinetic tuples -/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem seedCoeff_cutoff_tendsto_all
    (D : AdaptedInfraredCutoffData) {L B : ℝ} (hL : 1 ≤ L)
    (hSize : 1 ≤ packet7InitialRadius D / 2 * L) (hB : 0 < B)
    (r : ℕ) (u : Finset (Fin (4 * irDim (packet7InitialRadius D) B))) :
    ∃ v : ℂ, Tendsto (fun N : ℕ => seedCoeff ⟨D,L,zero_lt_one.trans_le hL,N⟩ B r u)
      atTop (𝓝 v) := by
  let w (N : ℕ) : Window := ⟨D,L,zero_lt_one.trans_le hL,N⟩
  by_cases hu : u.Nonempty
  · by_cases he : Even u.card
    · by_cases hr : 0 < r
      · exact finiteWindow_seedCoeff_cutoff_tendsto D hL hSize hB r hr u hu he
      · have hz (N : ℕ) : seedCoeff (w N) B r u = 0 := by
          have hp := Finset.card_pos.mpr hu
          have hLift (β : Fin u.card → Bool × Bool) (o : Slots u.card 0) :
              (lift (w N) r Fin.elim0 β o).plane = 0 :=
            finiteWindow_ordinaryLift_eq_zero_of_degree_gt (w N) r (by omega) β o
          simp only [seedCoeff, dite_eq_left hp, hLift,
            VectorMeasure.integral_zero_vectorMeasure, integral_zero, Finset.sum_const_zero]
        exact ⟨0,tendsto_const_nhds.congr fun N => (hz N).symm⟩
    · have ho := Nat.not_even_iff_odd.mp he
      exact ⟨0,tendsto_const_nhds.congr fun N =>
        (finiteWindowSeedCoeff_eq_zero_of_odd (w N) B r u ho).symm⟩
  · have hz : u.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hu)
    exact ⟨0,tendsto_const_nhds.congr fun N => by simp [seedCoeff, hz]⟩

private theorem preparedSeedOrder_coord_cutoff_tendsto
    (D : AdaptedInfraredCutoffData) {L B : ℝ} (hL : 1 ≤ L)
    (hSize : 1 ≤ packet7InitialRadius D / 2 * L) (hB : 0 < B) (g : ℝ)
    (z : ℂ) (hz : z ≠ -1)
    (hRatio : Tendsto (fun N : ℕ => zAt ⟨D,L,zero_lt_one.trans_le hL,N⟩ g 0) atTop (𝓝 z))
    (r : ℕ) (u : Finset (Fin (4 * irDim (packet7InitialRadius D) B))) :
    ∃ v : ℂ, Tendsto (fun N : ℕ => (basis _).coord u
      (finiteWindowAuxiliaryPreparedSeedOrder ⟨D,L,zero_lt_one.trans_le hL,N⟩ g B r)) atTop (𝓝 v) := by
  classical
  let w (N : ℕ) : Window := ⟨D,L,zero_lt_one.trans_le hL,N⟩
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  let Z (N : ℕ) := zAt (w N) g 0
  let b := basis (irDim c B)
  let K (t : ℂ) := localQuadratic c B (fun _ => 0) (fun ω =>
    (t * Complex.I * P.sqrtDisc, -t * ((ω : ℤ) : ℂ) * P.sqrtDisc))
  let V (N : ℕ) := ∑ S : Finset (Fin (4*irDim c B)),
    ((g : ℂ)^r * seedCoeff (w N) B r S) • b S
  obtain ⟨v,hv⟩ := seedCoeff_cutoff_tendsto_all D hL hSize hB r u
  have hV : Tendsto (fun N => b.coord u (V N)) atTop (𝓝 ((g : ℂ)^r * v)) := by
    simpa only [V, Module.Basis.coord_apply, Module.Basis.repr_sum_self] using
      hv.const_mul ((g : ℂ)^r)
  have hK : Continuous (fun t => b.coord u (if r = 0 then K t else 0)) := by
    split_ifs
    · simp only [K, localQuadratic, map_smul, map_sum, smul_eq_mul]
      fun_prop
    · rw [map_zero]
      exact continuous_const
  have hz₀ : 1 + z ≠ 0 := by
    intro h
    exact hz (by linear_combination h)
  have hDiv := (((tendsto_const_nhds (x := (1 : ℂ))).add hRatio).inv₀ hz₀).pow (u.card/2)
  refine ⟨_,(hDiv.mul (hV.sub (hK.continuousAt.tendsto.comp hRatio))).congr fun N => ?_⟩
  change (1 + Z N)⁻¹ ^ (u.card/2) * (b.coord u (V N) -
    b.coord u (if r = 0 then K (Z N) else 0)) = _
  change _ = b.coord u (rescaleEven (1 + Z N)⁻¹ (V N - if r = 0 then K (Z N) else 0))
  rw [coord_rescaleEven, map_sub]

private theorem shellCovariance_continuousOn_ratio_disc
    (P : GMT20Parameters) (c B : ℝ) (i : Fin (irDim c B)) :
    ContinuousOn (fun t => P.shellCovariance c B 0 t i) {t : ℂ | ‖t‖ < 1/2} := by
  let x := adaptedMode B ((irEquiv c B).symm i).1.1
  let a := (P.irCutoff c 0 x : ℂ)
  have ha : ‖a‖ ≤ 1 := by
    simpa only [a, Complex.norm_real, Real.norm_of_nonneg (P.irCutoff_mem c 0 x).1]
      using (P.irCutoff_mem c 0 x).2
  have hn (t : ℂ) (ht : ‖t‖ < 1/2) : 1 + t*a ≠ 0 := by
    have hsmall : ‖t*a‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans_lt (ht.trans (by norm_num))
    intro h
    have hNeg : t*a = -1 := by linear_combination h
    simp [hNeg] at hsmall
  unfold GMT20Parameters.shellCovariance GMT20Parameters.absorbedShell
  exact (continuousOn_const.mul ((continuous_const.mul
    (continuous_const.add continuous_id)).continuousOn.div
    (continuous_const.add (continuous_id.mul continuous_const)).continuousOn hn)).div_const _

private theorem centeredKineticTest_cutoff_tendsto
    (P : GMT20Parameters) (c B : ℝ) (K : Alg (irDim c B) →ₗ[ℂ] ℂ)
    {n : ℕ} (Y : Fin n → Alg (irDim c B)) (Z : ℕ → ℂ) (z : ℂ) (hz : ‖z‖ < 1/2)
    (hZ : Tendsto Z atTop (𝓝 z)) :
    Tendsto (fun N => centeredCumulantTest (Matrix.diagonal (P.shellCovariance c B 0 (Z N))) K Y)
      atTop (𝓝 (centeredCumulantTest (Matrix.diagonal (P.shellCovariance c B 0 z)) K Y)) := by
  let E := {t : ℂ | ‖t‖ < 1/2}
  let C (t : E) := Matrix.diagonal (P.shellCovariance c B 0 t.val)
  have hC (i j : Fin (irDim c B)) : Continuous (fun t : E => C t i j) := by
    by_cases h : i = j
    · subst j
      simp only [C, Matrix.diagonal_apply_eq]
      exact (shellCovariance_continuousOn_ratio_disc P c B i).comp_continuous
        continuous_subtype_val (fun t => t.property)
    · simpa only [C, Matrix.diagonal_apply_ne _ h] using continuous_const
  let A (t : E) := gaussianCovarianceJointCumulant (C t)
    (fun i => splitAlg (substitute (Y i)))
  let test := K.comp phiEmbed.toLinearMap
  let b := monomialBasis (irDim c B)
  have hRead (t : E) : centeredCumulantTest (C t) K Y =
      ∑ u, b.coord u (A t) * test (b u) := by
    rw [centeredCumulantTest_apply]
    change test (A t) = _
    conv_lhs => rw [← b.sum_repr (A t)]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  have hTest : Continuous (fun t : E => centeredCumulantTest (C t) K Y) := by
    simp only [hRead]
    apply continuous_finsetSum
    intro u _
    exact (gaussianCovarianceJointCumulant_coordinate_continuous C hC _ u).mul continuous_const
  let base : E := ⟨z,hz⟩
  let seq (N : ℕ) : E := if h : Z N ∈ E then ⟨Z N,h⟩ else base
  have hMem : ∀ᶠ N in atTop, Z N ∈ E := hZ.norm.eventually (gt_mem_nhds hz)
  have hs : Tendsto seq atTop (𝓝 base) := by
    apply tendsto_subtype_rng.mpr
    exact hZ.congr' (hMem.mono fun N h => by simp [seq, h])
  exact (hTest.continuousAt.tendsto.comp hs).congr'
    (hMem.mono fun N h => by simp [seq, h, C])

/-- At fixed auxiliary period every signed prepared kinetic tuple has
a cutoff limit once the actual incoming ratio converges inside its
covariance disc. Both the seed terms and the order-zero subtraction
use the same limiting incoming ratio. -/
theorem finiteWindowFirstKineticTuple_cutoff_tendsto_of_ratio
    (D : AdaptedInfraredCutoffData) {L B : ℝ} (hL : 1 ≤ L)
    (hSize : 1 ≤ packet7InitialRadius D / 2 * L) (hB : 0 < B) (g : ℝ)
    (z : ℂ) (hz : ‖z‖ < 1/2)
    (hRatio : Tendsto (fun N : ℕ => zAt ⟨D,L,zero_lt_one.trans_le hL,N⟩ g 0) atTop (𝓝 z))
    {r : ℕ} (p : Fin (r+1) → ℕ) :
    let w (N : ℕ) : Window := ⟨D,L,zero_lt_one.trans_le hL,N⟩
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let K := nativeKineticTestTwo c B
    ∃ v : ℂ, Tendsto (fun N => ((r+1).factorial : ℂ)⁻¹ *
      K (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal (P.shellCovariance c B 0 (zAt (w N) g 0)))
        (fun i => splitAlg (substitute (finiteWindowAuxiliaryPreparedSeedOrder (w N) g B (p i)))))))
      atTop (𝓝 v) := by
  classical
  intro w c P K
  let Z (N : ℕ) := zAt (w N) g 0
  let C (t : ℂ) := Matrix.diagonal (P.shellCovariance c B 0 t)
  have hz₀ : z ≠ -1 := by
    intro h
    norm_num [h] at hz
  let b := basis (irDim c B)
  let Y (N : ℕ) (i : Fin (r+1)) := finiteWindowAuxiliaryPreparedSeedOrder (w N) g B (p i)
  choose v hv using fun (i : Fin (r+1)) u =>
    preparedSeedOrder_coord_cutoff_tendsto D hL hSize hB g z hz₀ hRatio (p i) u
  let ι := Finset (Fin (4 * irDim c B))
  let read (s : Fin (r+1) → ι) (t : ℂ) :=
    centeredCumulantTest (C t) K (fun i => b (s i))
  have hRead (s : Fin (r+1) → ι) : Tendsto (fun N => read s (Z N)) atTop (𝓝 (read s z)) :=
    centeredKineticTest_cutoff_tendsto P c B K (fun i => b (s i)) Z z hz hRatio
  let F (N : ℕ) := centeredCumulantTest (n := r+1) (C (Z N)) K
  have hExpand (N : ℕ) : F N (Y N) = ∑ s : Fin (r+1) → ι,
      (∏ i, b.coord (s i) (Y N i)) * read s (Z N) := by
    have h : Y N = fun i => ∑ u : ι, b.repr (Y N i) u • b u :=
      funext fun i => (b.sum_repr (Y N i)).symm
    conv_lhs => rw [h]
    rw [(F N).map_sum]
    simp only [MultilinearMap.map_smul_univ, smul_eq_mul, Module.Basis.coord_apply]
    rfl
  have hSum := tendsto_finsetSum Finset.univ fun s _ =>
    (tendsto_finsetProd Finset.univ fun i _ => hv i (s i)).mul (hRead s)
  refine ⟨_, (hSum.const_mul (((r+1).factorial : ℂ)⁻¹)).congr fun N => ?_⟩
  rw [← hExpand N, centeredCumulantTest_apply]

/-- A single selected-chart disc and physical-period threshold give
cutoff limits for every fixed auxiliary kinetic tuple. The order and
the auxiliary period are chosen after the physical-period threshold. -/
theorem selectedFiniteWindowFirstKineticTuple_cutoff_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ δ > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < δ →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let Q := packet7C3Parameters D
      ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) (B : ℝ), 0 < B →
        ∀ (r : ℕ) (p : Fin (r+1) → ℕ),
          let w (N : ℕ) : Window := ⟨D,L,hL,N⟩
          let Y (N : ℕ) := finiteWindowAuxiliaryPreparedSeedOrder (w N) g B
          let C (N : ℕ) := Matrix.diagonal (Q.shellCovariance c B 0 (zAt (w N) g 0))
          ∃ v : ℂ, Tendsto (fun N => ((r+1).factorial : ℂ)⁻¹ *
            nativeKineticTestTwo c B (phiEmbed (gaussianCovarianceJointCumulant (C N)
              (fun i => splitAlg (substitute (Y N (p i))))))) atTop (𝓝 v) := by
  let lo := s.val / (4 * (1 + b * s.val))
  let K := Icc lo (1/2)
  have hlo : 0 < lo := div_pos s.property (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg P.hb.le s.property.le)))
  have hpos : K ⊆ Ioi 0 := fun _ h => hlo.trans_le h.1
  obtain ⟨γ,hγ,H⟩ :=
    finiteWindow_zAt_zero_cutoff_then_period_on_compact K isCompact_Icc hpos
  obtain ⟨d,C,hd,hC,hNative⟩ := selectedNativeUV_kinetic_le P
  let e := min (γ*s.val^2) (min d ((4*C)⁻¹))
  have he : 0 < e := lt_min (mul_pos hγ (pow_pos s.property _))
    (lt_min hd (inv_pos.mpr (mul_pos (by norm_num) hC)))
  refine ⟨e,he,?_⟩
  intro i g hg D c Q
  have hg₀ : ‖(g : ℂ)‖ < e := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hg
  have hδ : ‖(g : ℂ) / (Q.discriminant : ℂ)‖ < γ :=
    (norm_selected_div_discriminant_le P i (g : ℂ)).trans_lt
      ((div_lt_iff₀ (pow_pos s.property _)).mpr (hg₀.trans_le (min_le_left _ _)))
  have hNativeSmall : ‖nativeStepRatio D (g : ℂ) 0‖ < 1/4 := by
    refine ((hNative i g (hg₀.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).1).trans_lt ?_
    have hh := mul_lt_mul_of_pos_left (hg₀.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hC
    refine hh.trans_eq ?_
    field_simp
  obtain ⟨Z,hCut,hLim⟩ := H D (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2 g hδ
  have hZ : ∀ᶠ L in atTop, ‖Z L‖ < 1/2 :=
    hLim.norm.eventually (gt_mem_nhds (hNativeSmall.trans (by norm_num)))
  have hSize : ∀ᶠ L : ℝ in atTop, 1 ≤ c/2*L :=
    (tendsto_id.const_mul_atTop (packet7InitialRadius_half_pos D)).eventually_ge_atTop 1
  filter_upwards [hCut,hZ,hSize,eventually_ge_atTop (1 : ℝ)] with L hCut hZ hSize hL
  intro hLp B hB r p w Y F
  exact finiteWindowFirstKineticTuple_cutoff_tendsto_of_ratio D hL hSize hB g
    (Z L) hZ (hCut hLp) p

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
