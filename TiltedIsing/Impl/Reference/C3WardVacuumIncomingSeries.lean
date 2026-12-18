-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardVacuumIncomingReadout
public import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
public import TiltedIsing.Impl.Reference.C3WardShellVacuumCompensation
public import TiltedIsing.Impl.RG.ReferenceUVContractionProduct
import all TiltedIsing.Impl.Reference.GMT17PrintedRecursiveSeries
import all TiltedIsing.Impl.Reference.C3QuarticFirstOrder
import all TiltedIsing.Impl.Reference.C3WardGuardedPrefix
import all TiltedIsing.Impl.Reference.C3WardEven
import TiltedIsing.Impl.Reference.C3WardUVDiscGuard
import TiltedIsing.Impl.RG.FirstSourcesFiniteAlgebraNorm
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The occupied incoming action as a signed exterior series -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

noncomputable local instance wardIncomingFinite (m : ℕ) : FiniteDimensional ℂ (Alg m) :=
  Module.Finite.of_basis (basis m)

noncomputable local instance wardIncomingRing (m : ℕ) : NormedRing (Alg m) :=
  firstSourceFiniteAlgebraNormedRing (Alg m)

noncomputable local instance wardIncomingAlgebra (m : ℕ) : NormedAlgebra ℂ (Alg m) :=
  firstSourceFiniteAlgebraNormedAlgebra (Alg m)

local instance wardIncomingAddGroup (m : ℕ) : IsTopologicalAddGroup (Alg m) :=
  SeminormedAddCommGroup.toIsTopologicalAddGroup

local instance wardIncomingSMul (m : ℕ) : ContinuousSMul ℂ (Alg m) :=
  (IsBoundedSMul.of_norm_smul_le (NormedAlgebra.norm_smul_le (𝕜 := ℂ) (𝕜' := Alg m))).continuousSMul

/-- Assemble the restored pinned coordinates into the whole incoming
ordinary vertex, with one coupling weight for each occupied block.
The constant and singleton coordinates are zero on the actual restart.
The same pinned measures give the degree-weighted incoming mass. -/
theorem packet7C3WardUVRestart_hasSum_incoming_of_restoredOrders
    (G : AdaptedInfraredCutoffData) (A : ℝ) (hA : 0 < A) :
    let s := packet7InitialRadius G / 2
    let c := packet7InitialRadius G
    let P := packet7C3Parameters G
    ∃ R κ C L₀ : ℝ, 0 < R ∧ 0 < κ ∧ 0 < C ∧
      ∀ (L : ℝ) (hT : 0 < s*L) [Fact (0 < s*L)], L₀ ≤ L → 1 ≤ s*L →
        ∃ U : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) →
            ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
          let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
          let Mass (f r : ℕ) : ℝ≥0∞ :=
            if hf : 2 ≤ f then
              letI : Nonempty (Fin f ⊕ Fin 0) := ⟨.inl ⟨0, by omega⟩⟩
              nativeUVFamilyMass (referenceUV_torusSteinerWeight (s*L) κ)
                (fun (_ : Fin 0 → Bool) β => U f hf β r)
            else 0
          ∀ g ∈ ball (0 : ℂ) R,
            let z := g / (P.discriminant : ℂ)
            let W (r : ℕ) : Alg (irDim c L) := z^(r+1) •
              ∑ u : Finset (Fin (4*irDim c L)),
                if hu : 2 ≤ u.card then
                  (∑ β, ∫ᵛ x, packet7C3WardRetainedTest c L (s*L) a u β Fin.elim0 x
                    ∂[ContinuousLinearMap.mul ℝ ℂ;
                      referenceUV_restoreCoefficient (s*L) (U u.card hu β r)]) • basis _ u
                else 0
            (∑' f : ℕ, ENNReal.ofReal (A^f) *
              ∑' r : ℕ, ENNReal.ofReal (‖z‖^(r+1)) * Mass f r) ≤
                ENNReal.ofReal (C * ‖z‖) ∧
            HasSum W (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L) ∧
            Summable (fun r => ‖W r‖) := by
  classical
  intro s c P
  obtain ⟨ε,hε,L₀,N₀,hVac⟩ := packet7C3WardUVVacuum_ne_zero_on_disc G
  obtain ⟨γ,κ,C,hγ,hκ,hC,H⟩ := packet7C3WardUVRestart_hasSum_restoredOrders_and_mass G A hA
  let Δ : ℂ := P.discriminant
  have hΔ : 0 < ‖Δ‖ := norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr P.discriminant_pos.ne')
  let R := min ε (γ*‖Δ‖)
  refine ⟨R,κ,C,max 1 L₀,lt_min hε (mul_pos hγ hΔ),hκ,hC,?_⟩
  intro L hT _ hL hSide
  have hLpos : 0 < L := zero_lt_one.trans_le ((le_max_left _ _).trans hL)
  obtain ⟨U,hU⟩ := H L hT hLpos hSide
  refine ⟨U,?_⟩
  intro a Mass g hg z W
  have hSmall : ‖z‖ < γ := by
    change ‖g/Δ‖ < γ
    rw [norm_div, div_lt_iff₀ hΔ]
    exact (mem_ball_zero_iff.mp hg).trans_le (min_le_right _ _)
  obtain ⟨hMass,hCoord⟩ := hU g hSmall
  refine ⟨hMass,?_⟩
  let V := gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L
  have hVvac : scalarPart V = 0 := wardRestart_scalar_zero_of_uvGuard P packet7C3UVProfile c
    packet7Gaussian g L ((eventually_ge_atTop N₀).mono fun N hN =>
      hVac L ((le_max_right _ _).trans hL) N hN g (ball_subset_ball (min_le_left _ _) hg))
  have hVsign : wardSign (irDim c L) V = V :=
    (wardSign_actualStart G g L 1 1 (fun _ => 0) (fun _ => 0)).1
  have hsum : HasSum W V := by
    have hTerm (u : Finset (Fin (4*irDim c L))) :
        HasSum (fun r => if hu : 2 ≤ u.card then
          ((z^(r+1) * ∑ β, ∫ᵛ x, packet7C3WardRetainedTest c L (s*L) a u β Fin.elim0 x
            ∂[ContinuousLinearMap.mul ℝ ℂ;
              referenceUV_restoreCoefficient (s*L) (U u.card hu β r)]) • basis _ u)
          else 0) (((basis _).coord u V) • basis _ u) := by
      by_cases hu : 2 ≤ u.card
      · simpa only [dite_eq_left hu] using (hCoord u hu).smul_const (basis (irDim c L) u)
      have hzero : (basis _).coord u V = 0 := by
        by_cases hEmpty : u = ∅
        · subst u
          exact hVvac
        have hc : u.card = 1 := by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty); omega
        exact wardSign_even_coord hVsign u (by simp [hc])
      simp only [dite_eq_right hu, hzero, zero_smul]
      exact hasSum_zero
    rw [← (basis (irDim c L)).sum_repr V]
    refine (hasSum_sum fun u (_ : u ∈ Finset.univ) => hTerm u).congr_fun ?_
    intro r
    simp only [W, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> simp only [smul_smul, smul_zero]
  letI restrictScalarsReal : NormedSpace ℝ (Alg (irDim c L)) := NormedSpace.restrictScalars ℝ ℂ _
  let restrictScalarsFinite : FiniteDimensional ℝ (Alg (irDim c L)) :=
    FiniteDimensional.trans ℝ ℂ (Alg (irDim c L))
  exact ⟨hsum,(@summable_norm_iff ℕ (Alg (irDim c L)) _ restrictScalarsReal
    restrictScalarsFinite W).mpr hsum.summable⟩

private noncomputable def wardVacuumScalarMultilinear {m n : ℕ} (C : Fin m → ℂ) :
    MultilinearMap ℂ (fun _ : Fin n => Alg m) ℂ :=
  ExteriorAlgebra.algebraMapInv.toLinearMap.compMultilinearMap
    ((firstSourceCumulantMultilinear (V := Fin n)
      (externalCovarianceFunctional (d := m) (Matrix.diagonal C))).compLinearMap
        (fun _ => (splitAlg.comp substitute).toLinearMap))

private theorem wardVacuumScalarMultilinear_apply {m n : ℕ} (C : Fin m → ℂ)
    (V : Fin n → Alg m) :
    wardVacuumScalarMultilinear C V = ExteriorAlgebra.algebraMapInv
      (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (substitute (V i)))) := by
  simp only [wardVacuumScalarMultilinear, MultilinearMap.compLinearMap_apply,
    LinearMap.compMultilinearMap_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
    firstSourceCumulantMultilinear_gaussian]

/-- The actual scalar logarithm coefficient at a fixed arity is the
signed sum over all independently occupied incoming orders, with its
original activity factorial and its original Gaussian covariance. -/
theorem packet7C3WardVacuumLog_hasSum_occupiedOrders_of_incoming
    {m : ℕ} (C : Fin m → ℂ) (V : Alg m) (W : ℕ → Alg m)
    (hW : HasSum W V) (n : ℕ) :
    HasSum (fun k : Fin n → ℕ => ((n.factorial : ℂ)⁻¹) * ExteriorAlgebra.algebraMapInv
        (gaussianCovarianceJointCumulant (Matrix.diagonal C)
          (fun i => splitAlg (substitute (W (k i))))))
      (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
        (scalarPart ∘ₗ partialWick C) (substitute V)) n) := by
  classical
  let b := basis m
  let F := wardVacuumScalarMultilinear (n := n) C
  have hF (A : Fin n → Alg m) : F A = ExteriorAlgebra.algebraMapInv
      (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (substitute (A i)))) := wardVacuumScalarMultilinear_apply C A
  have hExpand (A : Fin n → Alg m) :
      F A = ∑ x : Fin n → Finset (Fin (4*m)), (∏ i, b.coord (x i) (A i)) * F (fun i => b (x i)) := by
    conv_lhs => rw [← funext (fun i : Fin n => b.sum_repr (A i))]
    simp only [F.map_sum, F.map_smul_univ, smul_eq_mul, Module.Basis.coord_apply]
  have hCoord (u : Finset (Fin (4*m))) : HasSum (fun r => b.coord u (W r)) (b.coord u V) :=
    hW.map (b.coord u) (b.coord u).toContinuousLinearMap.continuous
  have hTerm (x : Fin n → Finset (Fin (4*m))) : HasSum
      (fun k : Fin n → ℕ => (∏ i, b.coord (x i) (W (k i))) * F (fun i => b (x i)))
      ((∏ i, b.coord (x i) V) * F (fun i => b (x i))) := by
    have hProduct := GMT17Printed.hasSum_fin_product (fun i k => b.coord (x i) (W k))
      (fun i => (hCoord (x i)).summable.norm)
    simp_rw [show ∀ i, (∑' r, b.coord (x i) (W r)) = b.coord (x i) V from
      fun i => (hCoord (x i)).tsum_eq] at hProduct
    exact hProduct.mul_right (F (fun i => b (x i)))
  have hSum : HasSum (fun k : Fin n → ℕ => F (fun i => W (k i))) (F (fun _ => V)) := by
    rw [hExpand (fun _ => V)]
    exact (hasSum_sum fun x (_ : x ∈ Finset.univ) => hTerm x).congr_fun
      (fun k => hExpand (fun i => W (k i)))
  rw [vacuumLogCoefficient_eq_cumulant, ← hF (fun _ => V)]
  simpa only [hF] using hSum.mul_left ((n.factorial : ℂ)⁻¹)

private theorem wardOccupiedProbe_coord_measurable_bounded
    (c L T : ℝ) (a : ℂ) {f : ℕ} (β : Fin f → Bool × Bool)
    (u : Finset (Fin (4*irDim c L))) :
    let D (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) := (basis _).coord u
      (ExteriorAlgebra.ιMulti ℂ f (fun i => packet7C3RetainedPositionProbe c L T a (β i) (x (.inl i))))
    Measurable D ∧ ∃ B : ℝ, ∀ x, ‖D x‖ ≤ B := by
  by_cases hu : u.card = f
  · subst f
    exact packet7C3RetainedPositionProbe_test_measurable_bounded (q := 0) c L T a u β
  have hZero (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) :
      (basis _).coord u
        (ExteriorAlgebra.ιMulti ℂ f (fun i => packet7C3RetainedPositionProbe c L T a (β i) (x (.inl i)))) = 0 := by
    simpa only [ExteriorAlgebra.map_id, AlgHom.id_apply] using firstQuartic_coord_ιMulti_eq_zero
      (fun i => packet7C3RetainedPositionProbe c L T a (β i) (x (.inl i))) LinearMap.id u hu
  simp only [hZero, measurable_const, true_and, norm_zero]
  exact ⟨0, fun _ => le_rfl⟩

/-- The actual scalar cumulant of independently paired occupied vertices
equals a single integral of the signed cumulant of their position words.
The covariance is the outgoing scalar-shell covariance on the retained
Fourier carrier, and the product measure uses the same restored vertices. -/
theorem packet7C3WardVacuumCumulant_eq_integral_occupiedWords
    {n : ℕ} (P : GMT20Parameters) (c L T : ℝ) [Fact (0 < T)]
    (j : ℕ) (z a : ℂ) (f : Fin n → ℕ) (β : ∀ i, Fin (f i) → Bool × Bool)
    (K : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation] :
    let μ i := referenceUV_restoreCoefficient T (K i)
    let W (i : Fin n) (x : (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :=
      ExteriorAlgebra.ιMulti ℂ (f i)
        (fun k => packet7C3RetainedPositionProbe c L T a (β i k) (x (.inl k)))
    let V (i : Fin n) := ∑ u : Finset (Fin (4*irDim c L)),
      (∫ᵛ x, (basis _).coord u (W i x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ i]) • basis _ u
    let C := Matrix.diagonal (packet7C3WardShellVacuumCovariance P c L j z)
    ExteriorAlgebra.algebraMapInv
        (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (V i)))) =
      ∫ᵛ x, ExteriorAlgebra.algebraMapInv
        (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (W i (x i)))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct μ] := by
  intro μ W V C
  letI restoredFinite (i : Fin n) : IsFiniteMeasure (μ i).variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (K i))
  have hTest (i : Fin n) (u : Finset (Fin (4*irDim c L))) :
      (μ i).Integrable (fun x => (basis _).coord u (W i x)) := by
    obtain ⟨hmeas,B,hB⟩ := wardOccupiedProbe_coord_measurable_bounded c L T a (β i) u
    exact Integrable.of_bound hmeas.aestronglyMeasurable B (Eventually.of_forall hB)
  simpa only [wardVacuumScalarMultilinear_apply] using
    (referenceUV_coefficientProduct_pair_multilinear μ (basis (irDim c L))
      (wardVacuumScalarMultilinear (packet7C3WardShellVacuumCovariance P c L j z)) W hTest).symm

end TiltedIsing.Impl.Reference
