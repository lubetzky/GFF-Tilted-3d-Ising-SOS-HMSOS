-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryLiftReflectionPairing
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryLiftRotationPairing
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySeedQuarterTurn
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCompensatedRead
import all TiltedIsing.Impl.RG.SelectedFiniteWindowSuccessorKinetic
import all TiltedIsing.Impl.RG.FiniteWindowFieldMajorant
import all TiltedIsing.Impl.Reference.GMT17PureLocalInversion
import all TiltedIsing.Impl.Reference.SelectedOrdinaryReflection
import TiltedIsing.Impl.RG.ReferenceUVContractionPairing

/-! # Chiral reflection of the auxiliary seed from its signed coefficient transport -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

private theorem reflectionSeedCoeff (w : Window) (hL : 1 ≤ w.L) (B : ℝ) (hB : 0 < B)
    (r : ℕ) (S T : Finset (Fin (4 * irDim (packet7InitialRadius w.D) B)))
    (hCard : T.card = S.card) (d : ℂ)
    (hCoord : ∀ V, (basis _).coord T (nativeChiralReflectionAction (packet7InitialRadius_pos w.D) hB V) =
      d * (basis _).coord S V)
    (hTorus : ∀ (n : ℕ) {f : ℕ} (β : Fin f → Bool × Bool) (j : Slots f 0),
      ((lift w (n+1) Fin.elim0 β j).torus).map (fun x i => ((x i).1,-(x i).2)) =
        (lift w (n+1) Fin.elim0 (fun i => (!(β i).1,(β i).2)) j).torus) :
    seedCoeff w B r T = d * seedCoeff w B r S := by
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
    let o : Slots f 0 := .inl ⟨0,hf⟩
    let E : Equiv.Perm (Fin f → Bool × Bool) :=
      Equiv.piCongrRight (fun _ => Equiv.prodCongr (Equiv.swap false true) (Equiv.refl Bool))
    have hE (β : Fin f → Bool × Bool) : E β = fun i => (!(β i).1,(β i).2) := by
      funext i
      change (Equiv.swap false true (β i).1,(β i).2) = _
      apply Prod.ext
      · change Equiv.swap false true (β i).1 = !(β i).1
        cases (β i).1 <;> decide
      · rfl
    let I := Set.Ioc (-(B/2)) (B/2)
    let word (β : Fin f → Bool × Bool) (y : ℝ × ℝ) (x : Pos f 0) :=
      (List.ofFn fun i => field c B (β i) (x (.inl i) + y)).prod
    let μ (β : Fin f → Bool × Bool) := (lift w (r+1) Fin.elim0 β o).plane
    let Q := ContinuousLinearMap.mul ℝ ℂ
    let term (U : Finset (Fin (4*irDim c B))) (β : Fin f → Bool × Bool) :=
      ∫ y in I, ∫ z in I, ∫ᵛ x, (basis _).coord U (word β (y,z) x) ∂[Q; μ β]
    have hTerm (β : Fin f → Bool × Bool) : term T (E β) = d * term S β := by
      rw [hE]
      let β' := fun i => (!(β i).1,(β i).2)
      have hCont (γ : Fin f → Bool × Bool) (U : Finset (Fin (4*irDim c B))) :
          Continuous (fun p : (ℝ × ℝ) × Pos f 0 => (basis _).coord U (word γ p.1 p.2)) :=
        packet9NativeFieldProduct_coordinate_continuous w B f γ U
      let K := (((4 * irDim c B : ℝ) * ((irModes c B).card : ℝ) * ‖(B : ℂ)⁻¹ ^ 2‖)^f)
      have hBound (γ : Fin f → Bool × Bool) (U : Finset (Fin (4*irDim c B)))
          (y : ℝ × ℝ) (x : Pos f 0) : ‖(basis _).coord U (word γ y x)‖ ≤ K :=
        packet9NativeFieldProduct_coordinate_bound w B f γ y.1 y.2 x U
      have hp := finiteWindowLift_ordinary_secondReflection_haarFieldPair_of_torusMap
        w hL B hB r he β o ((basis _).coord T) (hTorus r β) (hCont β' T) ⟨K,hBound β' T⟩
      change (∫ y in I, ∫ z in I, ∫ᵛ x, (basis _).coord T
        (nativeChiralReflectionAction (packet7InitialRadius_pos w.D) hB (word β (y,z) x))
          ∂[Q; μ β]) = term T β' at hp
      rw [← hp, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with z
      let : IsFiniteMeasure (μ β).variation := liftPlaneFiniteVariation w hL (r+1) he β o
      have hInt : (μ β).Integrable (fun x => (basis _).coord S (word β (y,z) x)) :=
        Integrable.of_bound ((hCont β S).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          K (Filter.Eventually.of_forall (hBound β S (y,z)))
      simp only [hCoord]
      exact referenceUV_pair_const_mul _ _ hInt d
    rw [seedCoeff_expand w B (r+1) T hCard hf, seedCoeff_expand w B (r+1) S rfl hf]
    change (∑ β, term T β) = d * ∑ β, term S β
    rw [← Equiv.sum_comp E (term T), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun β _ => hTerm β)

/-- Signed reflection of the torus coefficients yields the exact
chiral reflection required of the actual auxiliary seed. -/
theorem finiteWindowAuxiliarySeed_reflection_of_torusMap (w : Window) (hL : 1 ≤ w.L)
    (g B : ℝ) (hB : 0 < B)
    (hTorus : ∀ (n : ℕ) {f : ℕ} (β : Fin f → Bool × Bool) (j : Slots f 0),
      ((lift w (n+1) Fin.elim0 β j).torus).map (fun x i => ((x i).1,-(x i).2)) =
        (lift w (n+1) Fin.elim0 (fun i => (!(β i).1,(β i).2)) j).torus) :
    nativeChiralReflectionAction (packet7InitialRadius_pos w.D) hB (seed w g B) = seed w g B := by
  classical
  let c := packet7InitialRadius w.D
  let e := nativeMomentumPerm nativeChiralReflection
    (nativeChiralReflection_mem_irModes (packet7InitialRadius_pos w.D) hB) nativeChiralitySwap
  let p : Fin (irDim c B) → ℂ := fun _ => 1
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
  have hCoeff (r : ℕ) := reflectionSeedCoeff w hL B hB r S (E S) hCard d hCoord hTorus
  have hRead (U : Finset (Fin (4*irDim c B))) :
      (basis _).coord U (seed w g B) = ∑' r, (g : ℂ)^r * seedCoeff w B r U := by
    change (basis (irDim c B)).coord U
      (∑ V : Finset (Fin (4*irDim c B)),
        (∑' r, (g : ℂ)^r * seedCoeff w B r V) • basis (irDim c B) V) = _
    simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  rw [hCoord, hRead, hRead, ← tsum_mul_left]
  exact tsum_congr fun r => by rw [hCoeff]; ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
