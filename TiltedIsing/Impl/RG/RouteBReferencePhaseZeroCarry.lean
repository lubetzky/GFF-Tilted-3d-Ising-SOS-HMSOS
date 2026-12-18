-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePhaseZeroFourier
public import TiltedIsing.Impl.RG.RouteBReferenceMeasure
import all TiltedIsing.Impl.RG.RouteBReferenceBareDiagonal
import TiltedIsing.Impl.RG.RouteBReferenceRawProjection
import Mathlib.Tactic

/-! # The zero-transfer diagonal of the phase-zero sampled input -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The direct diagonal carry at shell zero is the signed mass of the
 source measure, with the native normalization and edge amplitudes. -/
theorem routeBPhaseZeroTaylorRun_sourceCarry_zeroTransfer
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hb : 0 < b) (hbπ : 2 * b < Real.pi) (e : CoefficientRgEdge) (i : Fin 2)
    (hp : ∀ (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) k,
      ∀ᵐ x ∂(V 2 1 (by decide) χ α k).variation, x (.inl 0) = 0) :
    let G := physicalNativeShellChart A
    let a : Fin 2 → JetLeg := fun l => (![jetBlackLabel i, jetWhiteLabel i] l, JetMultiIndex.zero)
    let α := packet7C3SeedLabelEquiv G 2 (fun l => referenceTorus_jetToLabel (a l).1)
    let W f m hf χ α := routeBReferenceUVMeasure G g V f m hf χ α (hfin f m hf χ α)
    let weight (χ : Fin 1 → Bool) :=
      ∏ l, c e.2 (referenceLatticeOrientedFlavor G (if χ l then 0 else 1)) /
        ((infraredScale G.shell 0 : ℂ) * Weak51.packet9InitialDensity G g (if χ l then 1 else -1))
    (packet8RouteBReferencePhaseZeroTaylorRun A b g c V hfin).toPrimitive.sourceCarry 0 e i i =
      ((1 + nativeStepRatio G g 0)⁻¹ * (packet7C3SeedPhysicalFactor G 2 : ℂ)) *
        (∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) *
          ∑ χ, weight χ * W 2 1 (by decide) χ (α ∘ π) Set.univ) := by
  classical
  intro G a α W weight
  let p := routeBReferenceFieldPerm (m := 1) (f := 2) (by decide)
  let q : Fin 3 → ℝ × ℝ := 0
  let C : ℂ := (1 + nativeStepRatio G g 0)⁻¹ ^ (2 / 2 : ℕ) *
    ((Nat.factorial 2 : ℂ) * (Nat.factorial 1 : ℂ) * (packet7C3SeedPhysicalFactor G 2 : ℂ))
  have hq (l : Fin 3) : ‖q l‖ ≤ routeBReferenceSlotRadius G 2 1 (by decide) b l := by
    simp only [q, Pi.zero_apply, norm_zero, routeBReferenceSlotRadius]
    cases nativeUVC3LatticeSlots 2 1 (by decide) l with
    | inl _ =>
      exact mul_nonneg (le_trans zero_le_one (le_max_left _ _))
        (mul_nonneg (by norm_num) (div_nonneg G.shell.dStar.property.le (by positivity)))
    | inr _ => exact hb.le
  have h := routeBReferenceUVSample_mixed_projected_hasSum G g V 2 1
    (by decide) α weight (fun π χ => hfin 2 1 (by decide) χ (α ∘ π))
    (fun π χ k => hp χ (α ∘ π) k) b hb hbπ q (by simp [q]) hq
  let B := packet8RouteBReferencePhaseZeroTaylorRun A b g c V hfin
  have hrow (x : Fin 2 → Pt) :
      B.initial (e, []) 2 a (fun l => x l + anchor e) =
        C * ((Nat.factorial 2 : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) *
          ∑ χ, weight χ * routeBReferenceMixedSample G 2 1 (by decide) b
            (W 2 1 (by decide) χ (α ∘ π))
            (jetRelativePermute (p π) (routeB_bilinearSourceAnchor x)).val) := by
    have hf : 2 ≤ 2 ∧ Even 2 ∧ InfraredBalancedLabels (fun l => (a l).1) := by
      refine ⟨by decide, by decide, ?_⟩
      change InfraredBalancedLabels ![jetBlackLabel i, jetWhiteLabel i]
      unfold InfraredBalancedLabels
      rw [show (Finset.univ : Finset (Fin 2)) = {0,1} from by decide]
      fin_cases i <;> norm_num [Finset.filter_insert, Finset.filter_singleton, Matrix.cons_val_one,
        jetBlackLabel, jetWhiteLabel]
    have he : ((e, []) : PosWord).2.length ≤ 1 := by simp
    have hsource := routeBReferenceMixedSource_eq_projectedRow G b g c W (e, []) he 2 a
      (fun l => x l + anchor e) hf (fun _ => rfl)
    let y : RGAnchoredPositionTuple 2 :=
      ⟨fun l => Sum.elim (fun j => x j + anchor e) (anchor ∘ ([e] : List CoefficientRgEdge).get)
        (nativeUVC3LatticeSlots 2 1 hf.1 l) - (x 0 + anchor e), by exact sub_self _⟩
    have hy : y = routeB_bilinearSourceAnchor x := by
      apply Subtype.ext
      funext l
      fin_cases l
      · exact sub_self _
      · change x 1 + anchor e - (x 0 + anchor e) = x 1 - x 0
        abel
      · change anchor e - (x 0 + anchor e) = -x 0
        abel
    have hget (l : Fin 1) : ([e] : List CoefficientRgEdge).get l = e := by
      rw [Subsingleton.elim l 0]
      rfl
    have hsource' :
        routeBReferenceMixedSource G b g c W (e, []) 2 a (fun l => x l + anchor e) =
          ((Nat.factorial 2 : ℂ) * (Nat.factorial 1 : ℂ) * (packet7C3SeedPhysicalFactor G 2 : ℂ)) *
          ((Nat.factorial 2 : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) *
            ∑ χ, weight χ * routeBReferenceMixedSample G 2 1 (by decide) b
              (W 2 1 (by decide) χ (α ∘ π)) (jetRelativePermute (p π) y).val) *
          ∏ l : Fin 2, renormalizedLatticeCharacter
            (referencePlanar_legMomentum G.shell.p (a l).1) (x l + anchor e) := by
      dsimp only [Prod.fst, Prod.snd, List.length_cons, List.length_nil, Nat.zero_add] at hsource
      simp only [α, p, y, weight, hget, Nat.zero_add] at hsource ⊢
      exact hsource
    have hphase : (∏ l : Fin 2, renormalizedLatticeCharacter
        (referencePlanar_legMomentum G.shell.p (a l).1) (x l + anchor e)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun l _ => Complex.exp_ne_zero _)
    rw [routeBReferenceMixedSource_eq_phaseZero_mul] at hsource'
    have hdemod := mul_right_cancel₀ hphase hsource'
    change (Nat.factorial 1 : ℂ)⁻¹ * ((1 + nativeStepRatio G g 0)⁻¹ ^ (2 / 2 : ℕ) *
      routeBReferencePhaseZeroSource G b g c W (e, []) 2 a (fun l => x l + anchor e)) = _
    rw [hdemod, hy]
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, C, ← mul_assoc]
  have hmass (π : Equiv.Perm (Fin 2)) (χ : Fin 1 → Bool) :
      (∫ᵛ x, (1 : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; W 2 1 (by decide) χ (α ∘ π)]) =
        W 2 1 (by decide) χ (α ∘ π) Set.univ := by
    letI : IsFiniteMeasure (W 2 1 (by decide) χ (α ∘ π)).variation :=
      (routeBReferenceUVMeasure_finite_and_pinned G g V 2 1 (by decide)
        χ (α ∘ π) _ (hp χ (α ∘ π))).1
    rw [VectorMeasure.integral_const]
    exact one_mul _
  have hzero (x : ℝ × ℝ) : o4WardSamplingPhase 0 x = 1 := by
    simp [o4WardSamplingPhase, momentumPairing]
  have hChart : (packet7C3Parameters G).chartInv 0 = 0 := by
    simp [GMT20Parameters.chartInv]
  have hs := routeB_bilinearSourceAnchor.hasSum_iff.mpr (h.mul_left C)
  simp only [q, Pi.zero_apply, hChart, smul_zero,
    hzero, Finset.prod_const_one, mul_one] at hs
  dsimp only [W] at hmass
  simp_rw [hmass] at hs
  change sourceBilinearSymbol _ (bilinear e (B.initial (e, [])) _) 0 = _
  rw [item5_bilinearSymbol_zero, (hs.congr_fun hrow).tsum_eq]
  simp only [C, Nat.factorial_one, Nat.cast_one, mul_one, Nat.reduceDiv, pow_one]
  dsimp only [W]
  field_simp

end TiltedIsing.Impl.RG.Packet3
