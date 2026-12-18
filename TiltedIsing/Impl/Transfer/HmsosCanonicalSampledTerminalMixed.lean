-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledTerminalScalar
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledTerminalScalar
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledTerminalSummability
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowMoments
import TiltedIsing.Impl.RG.TorusFirstStepExternalCumulants
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesColourCoordinates
import Mathlib.Tactic

/-! # Mixed action of the sampled terminal integration -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG
open scoped FirstSourceGaussianBanach

namespace HmsosCanonicalSampledTerminalMoments

/-- Apply the final selected-field substitution before taking the terminal
log. The active covariance continues to act on the same discarded modes. -/
@[expose] noncomputable def selectedUnits {T : RGTorusShape} {d m : ℕ}
    (M : HmsosCanonicalSampledTerminalMoments T d m) (t : ℂ) :
    HmsosCanonicalSampledTerminalMoments T d m :=
  let s : GeneratorSpace 2 →ₗ[ℂ] GeneratorSpace 2 := t • LinearMap.id
  { M with
    retained := s.comp M.retained
    quadratic := ExteriorAlgebra.map s M.quadratic
    quadratic_even := by
      intro u hu
      have hs : gaussianDiagonalScale (fun _ : Fin 4 => t) = s := by
        ext x i
        rfl
      change (monomialBasis 2).coord u (ExteriorAlgebra.map s M.quadratic) = 0
      rw [← hs, initialEndpoint_diagonal_coordinate]
      exact mul_eq_zero_of_right _ (M.quadratic_even u hu) }

set_option backward.isDefEq.respectTransparency false in
private theorem selectedUnits_logCoefficient {T : RGTorusShape} {d m : ℕ}
    (M : HmsosCanonicalSampledTerminalMoments T d m) (t : ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (j : ℕ) :
    (M.selectedUnits t).logCoefficient A j =
      ExteriorAlgebra.map (t • LinearMap.id : GeneratorSpace 2 →ₗ[ℂ] _) (M.logCoefficient A j) := by
  let s : GeneratorSpace 2 →ₗ[ℂ] GeneratorSpace 2 := t • LinearMap.id
  let g := ExteriorAlgebra.map s
  have hexpect (V : Algebra d) : (M.selectedUnits t).expectation V = g (M.expectation V) := by
    change externalCovarianceFunctional M.covariance
      (ExteriorAlgebra.map (M.integrated.prod (s.comp M.retained)) V) = _
    rw [show M.integrated.prod (s.comp M.retained) =
      ((LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m).prodMap s).comp
        (M.integrated.prod M.retained) from rfl,
      ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
    exact LinearMap.congr_fun
      (torusFirstStep_fastFunctional_naturality_of_external M.covariance s) _
  change firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (M.selectedUnits t).expectation.toLinearMap (M.incoming A)) j =
    g (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries M.expectation.toLinearMap (M.incoming A)) j)
  rw [firstSourceOrdinaryLogCoefficient_map, firstSourceExternalMomentSeries_map]
  congr 1
  apply PowerSeries.ext
  intro n
  simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, ContinuousLinearMap.coe_coe, hexpect]

set_option backward.isDefEq.respectTransparency false in
/-- The mixed readout with the final selected-field change is the mixed
readout of the connected moments calculated directly in those units. -/
theorem selectedUnits_mixed_of_summable {T : RGTorusShape} {d m : ℕ}
    (M : HmsosCanonicalSampledTerminalMoments T d m) (Z t : ℂ)
    (P : (RGTorusEdgeOrbit T → ℂ) → Algebra 2)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (hA : Summable (M.logCoefficient (torusFirstStepProjectSources T E A)))
    (h₀ : Summable (M.logCoefficient 0)) :
    ((M.toReadouts P).rescale Z (T.scale : ℂ) t).mixed E A =
      ((M.selectedUnits t).toReadouts P).mixed E A := by
  let s : GeneratorSpace 2 →ₗ[ℂ] GeneratorSpace 2 := t • LinearMap.id
  let g := ExteriorAlgebra.map s
  let L := g.toLinearMap.toContinuousLinearMap
  let U := torusFirstStepProjectSources T E A
  have hmap (a : RGTorusEdgeOrbit T → ℂ) (ha : Summable (M.logCoefficient a)) :
      (∑' j, (M.selectedUnits t).logCoefficient a j) = g (∑' j, M.logCoefficient a j) := by
    simp_rw [selectedUnits_logCoefficient]
    exact (ha.hasSum.map L L.continuous).tsum_eq
  have hscalar (v : Algebra 2) : grassmannScalarPart 2 (g v) = grassmannScalarPart 2 v := by
    have h : (ExteriorAlgebra.algebraMapInv : Algebra 2 →ₐ[ℂ] ℂ).comp g =
        (ExteriorAlgebra.algebraMapInv : Algebra 2 →ₐ[ℂ] ℂ) := by
      ext x
      simp [g, ExteriorAlgebra.algebraMapInv]
    rw [grassmannScalarPart_eq_augmentation]
    exact DFunLike.congr_fun h v
  change g (M.actionAt U - M.actionAt 0) =
    (M.selectedUnits t).actionAt U - (M.selectedUnits t).actionAt 0
  simp only [actionAt, terminalLog, hmap U hA, hmap 0 h₀, hscalar,
    map_sub, map_add, map_smul, map_one]
  rfl

end HmsosCanonicalSampledTerminalMoments

set_option backward.isDefEq.respectTransparency false in
/-- The actual terminal Gaussian propagates a norm bound on the source
increment in the active input to the retained action. The threshold and
constant depend only on the discarded-mode count and covariance bounds.
The incoming fields and the retained action are in the same selected units.
The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. -/
theorem hmsosCanonicalSampledTerminalMixed_of_activeIncrement
    (b : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ {T : RGTorusShape} {d m n : ℕ}
        (M : HmsosCanonicalSampledTerminalMoments T d m)
        (e : Fin n ↪ Fin m) (g : Fin m → ℂ),
        n ≤ b → M.covariance = Matrix.diagonal g →
        (∀ i ∉ Set.range e, g i = 0) → (∀ a, ‖g (e a)‖ ≤ B) →
        ∀ (P : (RGTorusEdgeOrbit T → ℂ) → Algebra 2)
          (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E),
          let Aₜ := torusFirstStepProjectSources T E A
          ‖M.activeInteraction e 0‖ ≤ η → ‖M.activeInteraction e Aₜ‖ ≤ η →
          ‖(M.toReadouts P).mixed E A‖ ≤
            C * ‖M.activeInteraction e Aₜ - M.activeInteraction e 0‖ := by
  obtain ⟨K, hK, hop⟩ := terminalGaussian_bound_uniform b B hB
  let Q : Algebra 2 →L[ℂ] Algebra 2 :=
    (LinearMap.id - (Algebra.linearMap ℂ (Algebra 2)).comp (grassmannScalarPart 2)).toContinuousLinearMap
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  refine ⟨1 / (4 * K), 1 + ‖Q‖ * (4 * K), by positivity, by positivity, ?_⟩
  intro T d m n M e g hn hdiag hinactive hbound P E A Aₜ h₀ hA
  let F := firstSourceGaussianContinuous (d := 2) (Matrix.diagonal (g ∘ e))
  let U := M.activeInteraction e Aₜ
  let V := M.activeInteraction e 0
  let jointNormOne : NormOneClass (GaussianExternalAlgebra n 2) := firstSourceFiniteAlgebra_normOne _
  have hF : F 1 = 1 := by
    rw [firstSourceGaussianContinuous_apply, ← externalCovarianceFunctional_doubled]
    simp
  have hFbound (X : GaussianExternalAlgebra n 2) : ‖F X‖ ≤ K * ‖X‖ :=
    hop n hn (g ∘ e) hbound X
  obtain ⟨hU, hlogU⟩ := connectedSum_of_smallMoment F hF hK hFbound U hA
  obtain ⟨hV, hlogV⟩ := connectedSum_of_smallMoment F hF hK hFbound V h₀
  have halfBound : 1 / (4 * K) ≤ (1 / 2 : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hmom : ‖(F (NormedSpace.exp U) - 1) - (F (NormedSpace.exp V) - 1)‖ ≤
      K * (2 * ‖U - V‖) := by
    rw [sub_sub_sub_cancel_right, ← map_sub]
    exact (hFbound _).trans (mul_le_mul_of_nonneg_left
      (smallExp_sub_le (hA.trans halfBound) (h₀.trans halfBound)) hK₀.le)
  let X := ∑' j, M.logCoefficient Aₜ j
  let Y := ∑' j, M.logCoefficient 0 j
  have hL : ‖X - Y‖ ≤ (4 * K) * ‖U - V‖ := by
    dsimp only [X, Y]
    rw [sampledTerminal_connectedSum_eq M e g hdiag hinactive Aₜ,
      sampledTerminal_connectedSum_eq M e g hdiag hinactive 0]
    change ‖(∑' j, firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries F.toLinearMap U) j) -
        (∑' j, firstSourceOrdinaryLogCoefficient
          (firstSourceExternalMomentSeries F.toLinearMap V) j)‖ ≤ _
    rw [hlogU, hlogV]
    exact (shiftedSeries_sub_le (fun j => normalizedLogWeight (j + 1))
      (fun j => (normalizedLogWeight_succ_norm j).le) hU hV).trans
      ((mul_le_mul_of_nonneg_left hmom (by norm_num)).trans_eq (by ring))
  have hread : (M.toReadouts P).mixed E A = Q (X - Y) := by
    change (X - grassmannScalarPart 2 X • 1 + M.quadratic) -
      (Y - grassmannScalarPart 2 Y • 1 + M.quadratic) =
      X - Y - algebraMap ℂ (Algebra 2) (grassmannScalarPart 2 (X - Y))
    rw [Algebra.algebraMap_eq_smul_one, map_sub, sub_smul]
    abel
  rw [hread]
  calc
    _ ≤ ‖Q‖ * ‖X - Y‖ := Q.le_opNorm _
    _ ≤ ‖Q‖ * ((4 * K) * ‖U - V‖) := mul_le_mul_of_nonneg_left hL (norm_nonneg _)
    _ ≤ (1 + ‖Q‖ * (4 * K)) * ‖U - V‖ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)

set_option backward.isDefEq.respectTransparency false in
private noncomputable def sampledTerminalCoordinateBound : ℝ :=
  ∑ u : Finset (Fin 4), ‖((monomialBasis 2).coord u).toContinuousLinearMap‖

set_option backward.isDefEq.respectTransparency false in
private theorem sampledTerminalCoordinateBound_nonneg : 0 ≤ sampledTerminalCoordinateBound :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- Degree `n` of the terminal action in normalized Fourier field units.
Each selected field has amplitude `√(N/V)` in the final Berezin units,
so the coefficient test pays its inverse once per external leg. -/
@[expose] noncomputable def hmsosSampledTerminalDegreeMass
    (T : RGTorusShape) (n : ℕ) (X : Algebra 2) : ℝ :=
  (Real.sqrt (coefficientRgCanonicalVolume T / (T.scale : ℝ))) ^ n *
    ∑ u ∈ (Finset.univ.filter fun u : Finset (Fin 4) => u.card = n),
      ‖(monomialBasis 2).coord u X‖

set_option backward.isDefEq.respectTransparency false in
private theorem sampledTerminalDegreeMass_le (T : RGTorusShape) (n : ℕ) (X : Algebra 2) :
    hmsosSampledTerminalDegreeMass T n X ≤
      (Real.sqrt (coefficientRgCanonicalVolume T / (T.scale : ℝ))) ^ n *
        (sampledTerminalCoordinateBound * ‖X‖) := by
  classical
  unfold hmsosSampledTerminalDegreeMass sampledTerminalCoordinateBound
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (fun u _ => ((monomialBasis 2).coord u).toContinuousLinearMap.le_opNorm X)).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)

private theorem sampledTerminal_reserve_power {N V s hi v L : ℝ}
    (hN : 0 < N) (hs : 0 < s) (hV : V ≤ v * N ^ 2) (hhi : N * s ≤ hi)
    (hv : 0 ≤ v) (hL : 0 ≤ L) (n : ℕ) :
    (Real.sqrt (V / N)) ^ n * (L * s ^ (1 / 2 : ℝ)) ≤
      (Real.sqrt (v * hi)) ^ n * L * s ^ (1 / 2 - (n : ℝ) / 2) := by
  have hhi₀ : 0 ≤ hi := (by positivity : 0 ≤ N * s).trans hhi
  have hdiv : V / N ≤ (v * hi) / s := by
    calc
      _ ≤ v * N := (div_le_iff₀ hN).2 (by convert hV using 1; ring)
      _ ≤ _ := (le_div_iff₀ hs).2 (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hhi hv)
  have hsqrt : Real.sqrt (V / N) ≤ Real.sqrt (v * hi) * s ^ (-(1 / 2) : ℝ) := by
    apply (Real.sqrt_le_sqrt hdiv).trans_eq
    rw [Real.sqrt_div (mul_nonneg hv hhi₀), div_eq_mul_inv,
      Real.sqrt_eq_rpow s, Real.rpow_neg hs.le]
  calc
    _ ≤ (Real.sqrt (v * hi) * s ^ (-(1 / 2) : ℝ)) ^ n * (L * s ^ (1 / 2 : ℝ)) :=
      mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt _)
        le_rfl (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hs.le]
      rw [show -(1 / 2 : ℝ) * n = -(n : ℝ) / 2 by ring]
      calc
        _ = (Real.sqrt (v * hi)) ^ n * L * (s ^ (1 / 2 : ℝ) * s ^ (-(n : ℝ) / 2)) := by ring
        _ = _ := by rw [← Real.rpow_add hs]; congr 2; ring

set_option backward.isDefEq.respectTransparency false in
/-- The bounded terminal Gaussian preserves the marked gain in the actual
mixed readout. In normalized Fourier field units this gives the degree-two
and degree-four masses at the evaluated source. The incoming marked
`1/2` gain in the selected field units is preserved by the terminal
integration. The parameters are fixed by the discarded count,
covariance cap, shape cap and physical stop. Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. -/
theorem hmsosCanonicalSampledTerminalMixedReadout_of_activeReserve
    (b : ℕ) (B v hi : ℝ) (hB : 0 ≤ B) (hv : 0 ≤ v) :
    ∃ η η₀ C : ℝ, 0 < η ∧ 0 < η₀ ∧ 0 < C ∧
      ∀ L : ℝ, 0 ≤ L →
      ∀ {T : RGTorusShape} {d m n : ℕ}
        (M : HmsosCanonicalSampledTerminalMoments T d m)
        (e : Fin n ↪ Fin m) (g : Fin m → ℂ),
        n ≤ b → M.covariance = Matrix.diagonal g →
        (∀ i ∉ Set.range e, g i = 0) → (∀ a, ‖g (e a)‖ ≤ B) →
        ∀ (P : (RGTorusEdgeOrbit T → ℂ) → Algebra 2) (Z t : ℂ)
          (D : InfraredShellData) (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E),
          let s := infraredScale D (M.J + 1)
          let Aₜ := torusFirstStepProjectSources T E A
          let Mₜ := M.selectedUnits t
          let S := (M.toReadouts P).rescale Z (T.scale : ℂ) t
          (T.scale : ℝ) * s ≤ hi →
          coefficientRgCanonicalVolume T ≤ v * (T.scale : ℝ) ^ 2 →
          ‖M.activeInteraction e 0‖ ≤ η₀ → ‖M.activeInteraction e Aₜ‖ ≤ η₀ →
          ‖Mₜ.activeInteraction e 0‖ ≤ η → ‖Mₜ.activeInteraction e Aₜ‖ ≤ η →
          ‖Mₜ.activeInteraction e Aₜ - Mₜ.activeInteraction e 0‖ ≤ L * s ^ (1 / 2 : ℝ) →
          ‖S.mixed E A‖ ≤ C * L * s ^ (1 / 2 : ℝ) ∧
          ‖S.mixed E A‖ ≤ C * L * Real.sqrt hi * (T.scale : ℝ) ^ (-(1 / 2) : ℝ) ∧
            ∀ f ∈ ({2, 4} : Finset ℕ),
              hmsosSampledTerminalDegreeMass T f (S.mixed E A) ≤
                C * L * s ^ (1 / 2 - (f : ℝ) / 2) := by
  classical
  obtain ⟨η, C₀, hη, hC₀, hmixed⟩ := hmsosCanonicalSampledTerminalMixed_of_activeIncrement b B hB
  obtain ⟨η₀, hη₀, hsum⟩ := hmsosCanonicalSampledTerminalSummability_of_activeBound b B hB
  let C₁ := sampledTerminalCoordinateBound * C₀
  let F f := (Real.sqrt (v * hi)) ^ f * C₁
  let C := C₀ + ∑ f ∈ ({2, 4} : Finset ℕ), F f
  have hF f : 0 ≤ F f := by
    dsimp only [F, C₁]
    positivity [sampledTerminalCoordinateBound_nonneg]
  have hC : C₀ ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun f _ => hF f)
  refine ⟨η, η₀, C, hη, hη₀, hC₀.trans_le hC, ?_⟩
  intro L hL T d m n M e g hn hdiag hinactive hbound P Z t D E A s Aₜ Mₜ S hstop hvol
    h₀ hA h₀' hA' hd
  have hsa := (hsum M e g hn hdiag hinactive hbound Aₜ hA).of_norm
  have hs₀ := (hsum M e g hn hdiag hinactive hbound 0 h₀).of_norm
  have hread : S.mixed E A = (Mₜ.toReadouts P).mixed E A :=
    M.selectedUnits_mixed_of_summable Z t P E A hsa hs₀
  have hm : ‖S.mixed E A‖ ≤ C₀ * (L * s ^ (1 / 2 : ℝ)) := by
    rw [hread]
    exact (hmixed Mₜ e g hn hdiag hinactive hbound P E A h₀' hA').trans
      (mul_le_mul_of_nonneg_left hd hC₀.le)
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hmarked : ‖S.mixed E A‖ ≤ C * L * s ^ (1 / 2 : ℝ) := by
    refine hm.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hC (by positivity)
  have hN : 0 < (T.scale : ℝ) := Nat.cast_pos.mpr T.scale.pos
  have hhi : 0 ≤ hi := (mul_nonneg hN.le hs.le).trans hstop
  have hscale : s ≤ hi / (T.scale : ℝ) := (le_div_iff₀ hN).2 (by simpa only [mul_comm] using hstop)
  have hdecay : s ^ (1 / 2 : ℝ) ≤ Real.sqrt hi * (T.scale : ℝ) ^ (-(1 / 2) : ℝ) := by
    refine (Real.rpow_le_rpow hs.le hscale (by norm_num : 0 ≤ (1 / 2 : ℝ))).trans_eq ?_
    rw [Real.div_rpow hhi hN.le, Real.sqrt_eq_rpow hi, Real.rpow_neg hN.le, div_eq_mul_inv]
  refine ⟨hmarked, hmarked.trans ?_, fun f hf => ?_⟩
  · rw [mul_assoc (C * L)]
    exact mul_le_mul_of_nonneg_left hdecay (mul_nonneg (hC₀.le.trans hC) hL)
  have hFle : F f ≤ C :=
    (Finset.single_le_sum (f := F) (fun i _ => hF i) hf).trans
      (le_add_of_nonneg_left hC₀.le)
  calc
    _ ≤ (Real.sqrt (coefficientRgCanonicalVolume T / (T.scale : ℝ))) ^ f *
          (sampledTerminalCoordinateBound * ‖S.mixed E A‖) := sampledTerminalDegreeMass_le T f _
    _ ≤ (Real.sqrt (coefficientRgCanonicalVolume T / (T.scale : ℝ))) ^ f *
          ((C₁ * L) * s ^ (1 / 2 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [C₁, mul_assoc] using mul_le_mul_of_nonneg_left hm sampledTerminalCoordinateBound_nonneg
    _ ≤ (Real.sqrt (v * hi)) ^ f * (C₁ * L) * s ^ (1 / 2 - (f : ℝ) / 2) :=
      sampledTerminal_reserve_power (Nat.cast_pos.mpr T.scale.pos) hs hvol hstop hv
        (mul_nonneg (mul_nonneg sampledTerminalCoordinateBound_nonneg hC₀.le) hL) f
    _ = F f * L * s ^ (1 / 2 - (f : ℝ) / 2) := by dsimp only [F]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFle hL) (by positivity)

end TiltedIsing.Impl.Transfer

end
