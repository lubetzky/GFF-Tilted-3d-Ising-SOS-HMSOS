-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorJetSites
public import TiltedIsing.Impl.Reference.GMT17PureLocalOnsiteCarry
import Mathlib.Tactic

/-!
# The prescribed quartic on the full Taylor-jet carrier

The on-site quartic uses just the value labels. Its one-vertex shell
integration is the uncontracted quartic, by oddness of the shell at
coincident sites. This is the order-one cancellation used in
the proof of Lemma 5.22 [`lem:reference-history-derivatives`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock SiteCluster

variable (P : GMT20Parameters) (c0 : ℝ)

/-- Prescribed local quartic on the full jet carrier, before the cell-area factor. -/
noncomputable def taylorJetQuartic (N : ℕ) : Algebra (taylorJetDim N) :=
  ∑ j : Fin N × Fin N, (List.ofFn fun ℓ : Fin 4 =>
    taylorJetGenerator N (legPlus ℓ) ((j, legChir ℓ), 0)).prod

private theorem taylorJetReadout_value (L : ℝ) (N : ℕ) (plus : Bool) (j : Fin N × Fin N)
    (w : ℤˣ) :
    taylorJetReadout c0 L N (taylorJetGenerator N plus ((j, w), 0)) =
      positionField c0 L N plus w j := by
  rw [taylorJetReadout_generator]
  simp [modeWeightedPositionField, positionField, taylorJetMultiplier, signedSamplePhase]

/-- The on-site jet polynomial is the prescribed mode endpoint after
multiplication by the grid cell area. -/
theorem localQuartic_eq_taylorJetQuartic (L : ℝ) (hL : L ≠ 0) (N : ℕ)
    (hN0 : 0 < N) (hN : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N) :
    localQuartic c0 L = ((L : ℂ) / N) ^ 2 •
      taylorJetReadout c0 L N (taylorJetQuartic N) := by
  rw [localQuartic_eq_sampled c0 L hL N hN0 hN, taylorJetQuartic, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    map_mul, taylorJetReadout_value, mul_assoc]
  rfl

private theorem taylorJetCov_samePoint_value_eq_zero (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) (k : ℕ) (z : ℂ) (j : Fin N × Fin N) (w w' : ℤˣ) :
    siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.shellCovariance c0 L k z) (taylorJetEquiv N ((j, w), 0))
        (taylorJetEquiv N ((j, w'), 0)) = 0 := by
  have h := P.derivativeSiteCov_samePoint_value_eq_zero c0 hc hL hN k z j w w'
  simpa [siteCov, derivativeBlack, derivativeWhite, derivativeWeight, taylorJetProbe,
    taylorJetMultiplier] using h

/-- The first connected coefficient on an on-site prescribed quartic is
exactly the quartic carry. The contribution of one prescribed endpoint to
the mass and derivative jets is therefore zero. -/
theorem siteLogCoefficient_one_taylorJetQuartic (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) (k : ℕ) (z : ℂ) :
    siteLogCoefficient
      (siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
        (P.shellCovariance c0 L k z)) (taylorJetQuartic N) 1 =
    taylorJetQuartic N := by
  classical
  let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
    (P.shellCovariance c0 L k z)
  unfold taylorJetQuartic
  rw [siteLogCoefficient_one_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let w : Fin 2 → ℤˣ := fun i => if i = 0 then 1 else -1
  let f (i : Fin 2) := taylorJetEquiv N ((j, w i), 0)
  let B (i : Fin 2) (p : Fin (taylorJetDim N)) : ℂ := if f i = p then 1 else 0
  let Z : Algebra 2 := (List.ofFn fun ℓ : Fin 4 =>
    ExteriorAlgebra.ι ℂ (if legPlus ℓ then whiteVector (if legChir ℓ = 1 then 0 else 1)
      else blackVector (if legChir ℓ = 1 then 0 else 1))).prod
  have hB : (Matrix.of fun i j => ∑ a, ∑ b, B i a * C a b * B j b) = 0 := by
    ext i j
    simp only [Matrix.of_apply, Matrix.zero_apply, B, ite_mul, zero_mul, mul_ite, mul_one,
      mul_zero, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact P.taylorJetCov_samePoint_value_eq_zero c0 hc hL hN k z _ _ _
  have hf :
      ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap B B) Z =
      (List.ofFn fun ℓ : Fin 4 => taylorJetGenerator N (legPlus ℓ) ((j, legChir ℓ), 0)).prod := by
    simp only [Z, map_list_prod, List.map_ofFn]
    congr 1
    apply congrArg List.ofFn
    funext ℓ
    fin_cases ℓ <;> simp [legPlus, legChir, taylorJetGenerator, B, f, w,
      ExteriorAlgebra.map_apply_ι, firstStepGaussianLinearGeneratorMap_black,
      firstStepGaussianLinearGeneratorMap_white, Finset.sum_ite_eq]
  rw [← hf]
  exact siteLogCoefficient_one_map_eq_of_zero_covariance C B B Z hB

end TiltedIsing.Impl.Reference.GMT20Parameters
