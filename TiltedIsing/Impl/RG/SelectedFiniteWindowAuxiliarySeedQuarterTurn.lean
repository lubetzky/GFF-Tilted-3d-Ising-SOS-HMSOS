-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryLiftRotationPairing
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryLiftRotationPairing
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCompensatedRead
import all TiltedIsing.Impl.RG.SelectedFiniteWindowSuccessorKinetic
import all TiltedIsing.Impl.RG.FiniteWindowFieldMajorant
import all TiltedIsing.Impl.Reference.SelectedOrdinaryModePhase
import all TiltedIsing.Impl.Reference.GMT17PureLocalInversion
import TiltedIsing.Impl.Reference.W4B1OrdinarySector

/-! # Quarter-turn invariance of the auxiliary finite-window seed -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

private theorem phasedCoord {m : ℕ} (e : Equiv.Perm (Fin m)) (p : Fin m → ℂ)
    (S : Finset (Fin (4*m))) :
    ∃ d : ℂ, ((basis m).coord (S.map (signedModeIndex e).toEmbedding)).comp
        (phasedModeMap e p).toLinearMap = d • (basis m).coord S := by
  classical
  obtain ⟨d, hd⟩ := phasedModeMap_basis e p S
  refine ⟨d, (basis m).ext ?_⟩
  intro U
  by_cases h : U = S
  · subst U
    simp [hd, Module.Basis.coord_apply]
  · obtain ⟨a, ha⟩ := phasedModeMap_basis e p U
    have hm : U.map (signedModeIndex e).toEmbedding ≠ S.map (signedModeIndex e).toEmbedding :=
      fun hEq => h (Finset.map_injective _ hEq)
    simp [ha, Ne.symm hm, Ne.symm h, Module.Basis.coord_apply]

private theorem seedCoeff_expand (w : Window) (B : ℝ) (r : ℕ)
    (U : Finset (Fin (4*irDim (packet7InitialRadius w.D) B))) {f : ℕ}
    (hU : U.card = f) (hf : 0 < f) :
    seedCoeff w B r U = ∑ β : Fin f → Bool × Bool,
      ∫ y in Set.Ioc (-(B/2)) (B/2), ∫ z in Set.Ioc (-(B/2)) (B/2),
        ∫ᵛ x, (basis _).coord U
          ((List.ofFn fun i => field (packet7InitialRadius w.D) B (β i)
            (x (.inl i) + (y,z))).prod) ∂[ContinuousLinearMap.mul ℝ ℂ;
              (lift w r Fin.elim0 β (.inl ⟨0,hf⟩)).plane] := by
  subst f
  unfold seedCoeff
  rw [dite_eq_left hf]
  rfl

private theorem quarterTurnSeedCoeff (w : Window) (hL : 1 ≤ w.L) (B : ℝ)
    (hB : 0 < B) (r : ℕ) (S T : Finset (Fin (4 * irDim (packet7InitialRadius w.D) B)))
    (hCard : T.card = S.card) (d : ℂ)
    (hCoord : ∀ V, (basis _).coord T (nativeQuarterTurnAction (packet7InitialRadius_pos w.D) hB V) =
      d * (basis _).coord S V) : seedCoeff w B r T = d * seedCoeff w B r S := by
  classical
  cases r with
  | zero => simp only [auxiliarySeedCoeff_zeroOrder, mul_zero]
  | succ r =>
    by_cases hf : 0 < S.card
    swap
    · simp [seedCoeff, hCard, hf]
    by_cases he : Even S.card
    swap
    · rw [finiteWindowSeedCoeff_eq_zero_of_odd w B _ T (hCard ▸ Nat.not_even_iff_odd.mp he),
        finiteWindowSeedCoeff_eq_zero_of_odd w B _ S (Nat.not_even_iff_odd.mp he), mul_zero]
    let c := packet7InitialRadius w.D
    let f := S.card
    let o : Slots f 0 := .inl ⟨0, hf⟩
    let I := Set.Ioc (-(B/2)) (B/2)
    let word (β : Fin f → Bool × Bool) (p : ℝ × ℝ) (x : Pos f 0) :=
      (List.ofFn fun i => field c B (β i) (x (.inl i) + p)).prod
    let μ (β : Fin f → Bool × Bool) := (lift w (r+1) Fin.elim0 β o).plane
    let Q := ContinuousLinearMap.mul ℝ ℂ
    have expand (U : Finset (Fin (4*irDim c B))) (hU : U.card = f) :
        seedCoeff w B (r+1) U = ∑ β, ∫ y in I, ∫ z in I, ∫ᵛ x,
          (basis _).coord U (word β (y,z) x) ∂[Q; μ β] := by
      exact seedCoeff_expand w B (r+1) U hU hf
    rw [expand T hCard, expand S rfl, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro β _
    let K : ℝ := max 1 (((4 * irDim c B : ℝ) * ((irModes c B).card : ℝ) *
      ‖(B : ℂ)⁻¹ ^ 2‖)^f)
    have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let a : ℂ := (K : ℂ)⁻¹
    have ha : a ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hK.ne')
    let read := a • (basis _).coord T
    have hCont (U : Finset (Fin (4*irDim c B))) :
        Continuous (fun p : (ℝ × ℝ) × Pos f 0 => (basis _).coord U (word β p.1 p.2)) :=
      packet9NativeFieldProduct_coordinate_continuous w B f β U
    have hBound (U : Finset (Fin (4*irDim c B))) (y : ℝ × ℝ) (x : Pos f 0) :
        ‖(basis _).coord U (word β y x)‖ ≤ K :=
      (packet9NativeFieldProduct_coordinate_bound w B f β y.1 y.2 x U).trans (le_max_right _ _)
    have hRead : Continuous (fun p : (ℝ × ℝ) × Pos f 0 => read (word β p.1 p.2)) :=
      continuous_const.mul (hCont T)
    have hReadBound (y : ℝ × ℝ) (x : Pos f 0) : ‖read (word β y x)‖ ≤ 1 := by
      change ‖a * (basis _).coord T (word β y x)‖ ≤ 1
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK,
        inv_mul_le_iff₀ hK, mul_one]
      exact hBound T y x
    let : IsFiniteMeasure (μ β).variation := liftPlaneFiniteVariation w hL (r+1) he β o
    have hInt (U : Finset (Fin (4*irDim c B))) (y : ℝ × ℝ) :
        (μ β).Integrable (fun x => (basis _).coord U (word β y x)) :=
      Integrable.of_bound ((hCont U).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        K (Filter.Eventually.of_forall (hBound U y))
    have hp := finiteWindowLift_ordinary_quarterTurn_haarFieldPair w hL B hB r he β o read
      hRead hReadBound
    change (∫ y in I, ∫ z in I, ∫ᵛ x, read
        (nativeQuarterTurnAction (packet7InitialRadius_pos w.D) hB (word β (y,z) x))
        ∂[Q; μ β]) = (∫ y in I, ∫ z in I, ∫ᵛ x, read (word β (y,z) x) ∂[Q; μ β]) at hp
    simp only [read, LinearMap.smul_apply, smul_eq_mul, hCoord, ← mul_assoc] at hp
    have pull (b : ℂ) (U : Finset (Fin (4*irDim c B))) :
        (∫ y in I, ∫ z in I, ∫ᵛ x, b * (basis _).coord U (word β (y,z) x)
          ∂[Q; μ β]) = b * (∫ y in I, ∫ z in I, ∫ᵛ x,
          (basis _).coord U (word β (y,z) x) ∂[Q; μ β]) := by
      simp_rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      apply integral_congr_ae
      filter_upwards [] with z
      exact referenceUV_pair_const_mul _ _ (hInt U (y,z)) b
    rw [pull, pull, mul_assoc] at hp
    exact (mul_left_cancel₀ ha hp).symm

/-- The actual auxiliary seed is invariant under quarter rotation for every
positive evaluation period and every coupling. -/
theorem finiteWindowAuxiliarySeed_quarterTurn (w : Window) (hL : 1 ≤ w.L)
    (g B : ℝ) (hB : 0 < B) :
    nativeQuarterTurnAction (packet7InitialRadius_pos w.D) hB (seed w g B) = seed w g B := by
  classical
  let c := packet7InitialRadius w.D
  let e := nativeMomentumPerm nativeQuarterTurnPerm
    (nativeQuarterTurn_mem_irModes (packet7InitialRadius_pos w.D) hB) (Equiv.refl ℤˣ)
  let p (a : Fin (irDim c B)) : ℂ := Complex.I * ((((irEquiv c B).symm a).2 : ℤ) : ℂ)
  let E := (signedModeIndex e).finsetCongr
  apply (basis (irDim c B)).ext_elem
  intro T
  obtain ⟨S, rfl⟩ := E.surjective T
  change (basis _).coord (E S) (phasedModeMap e p (seed w g B)) =
    (basis _).coord (E S) (seed w g B)
  obtain ⟨d, hd⟩ := phasedCoord e p S
  have hCoord (V : Alg (irDim c B)) :
      (basis _).coord (E S) (phasedModeMap e p V) = d * (basis _).coord S V :=
    LinearMap.congr_fun hd V
  have hCard : (E S).card = S.card := Finset.card_map _
  have hCoeff (r : ℕ) := quarterTurnSeedCoeff w hL B hB r S (E S) hCard d hCoord
  have hRead (U : Finset (Fin (4*irDim c B))) :
      (basis _).coord U (seed w g B) = ∑' r, (g : ℂ)^r * seedCoeff w B r U := by
    change (basis (irDim c B)).coord U
      (∑ V : Finset (Fin (4*irDim c B)),
        (∑' r, (g : ℂ)^r * seedCoeff w B r V) • basis (irDim c B) V) = _
    simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  rw [hCoord, hRead, hRead, ← tsum_mul_left]
  exact tsum_congr fun r => by rw [hCoeff]; ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
