-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeCoefficientBase
import TiltedIsing.Impl.Reference.SelectedOrdinaryHaarCoordinates
import TiltedIsing.Impl.RG.ReferenceUVAnchoredFamily
import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
import Mathlib.Tactic

/-! # Anchoring the actual ordinary native coefficient rows -/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51

/-- Pin an ordinary row at its first fermion in the square chart. This is
a pushforward of the signed measure under common translation. -/
@[expose] noncomputable def nativeOrdinaryFirstPinned {f : ℕ} (hf : 0 < f)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ :=
  U.map (referenceUV_reanchor (.inl ⟨0, hf⟩))

/-- Pinning preserves finite variation and puts the distinguished
occurrence at zero on the whole variation measure. -/
theorem nativeOrdinaryFirstPinned_finite_and_pinned {f : ℕ} (hf : 0 < f)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] :
    IsFiniteMeasure (nativeOrdinaryFirstPinned hf U).variation ∧
      ∀ᵐ x ∂(nativeOrdinaryFirstPinned hf U).variation, x (.inl ⟨0, hf⟩) = 0 := by
  let pin := referenceUV_reanchor (G := ℝ × ℝ) (Sum.inl ⟨0, hf⟩ : Fin f ⊕ Fin 0)
  have hpin : Measurable (pin : ((Fin f ⊕ Fin 0) → ℝ × ℝ) → _) :=
    referenceUV_reanchor_measurable _
  change IsFiniteMeasure (U.map pin).variation ∧
    ∀ᵐ x ∂(U.map pin).variation, x (.inl ⟨0, hf⟩) = 0
  refine ⟨isFiniteMeasure_of_le _ VectorMeasure.variation_map_le, ?_⟩
  rw [ae_iff]
  let E : Set ((Fin f ⊕ Fin 0) → ℝ × ℝ) := {x | x (.inl ⟨0, hf⟩) ≠ 0}
  have hE : MeasurableSet E :=
    ((measurableSet_singleton (0 : ℝ × ℝ)).preimage (measurable_pi_apply (Sum.inl ⟨0, hf⟩ : Fin f ⊕ Fin 0))).compl
  have hpre : pin ⁻¹' E = ∅ := by
    ext x
    simp [E, pin, referenceUV_reanchor]
  exact le_antisymm ((Measure.le_iff.mp VectorMeasure.variation_map_le E hE).trans_eq
    (by rw [Measure.map_apply hpin hE, hpre, measure_empty])) bot_le

/-- The signed Haar readout of an even ordinary word is unchanged by
pinning the first fermion. Neutral coordinates are translation invariant
and Haar averaging annihilates the other coordinates in both words. -/
theorem nativeCenteredPairedWord_firstPinned {f : ℕ}
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) (hf : 0 < f) (he : Even f)
    (β : Fin f → Bool × Bool)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] :
    nativeCenteredPairedWord c L T a β (nativeOrdinaryFirstPinned hf U) =
      nativeCenteredPairedWord c L T a β U := by
  classical
  let pin := referenceUV_reanchor (G := ℝ × ℝ) (Sum.inl ⟨0, hf⟩ : Fin f ⊕ Fin 0)
  have hpin : Measurable (pin : ((Fin f ⊕ Fin 0) → ℝ × ℝ) → _) :=
    referenceUV_reanchor_measurable _
  let pinnedFinite : IsFiniteMeasure (nativeOrdinaryFirstPinned hf U).variation :=
    (nativeOrdinaryFirstPinned_finite_and_pinned hf U).1
  apply (basis _).ext_elem_iff.mpr
  intro u
  change (basis _).coord u (nativeCenteredPairedWord c L T a β (nativeOrdinaryFirstPinned hf U)) =
    (basis _).coord u (nativeCenteredPairedWord c L T a β U)
  rw [nativeCenteredPairedWord_coord_eq_haarNeutral c L T a u he,
    nativeCenteredPairedWord_coord_eq_haarNeutral c L T a u he]
  split_ifs with h <;> try rfl
  let F (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) :=
    nativeCenteredRetainedRead c L T a ((basis _).coord u) f β (x ∘ Sum.inl)
  have hF : F ∘ pin = F := by
    funext x
    change nativeCenteredRetainedRead c L T a ((basis _).coord u) f β
      (fun i => x (.inl i) - x (.inl ⟨0, hf⟩)) =
        nativeCenteredRetainedRead c L T a ((basis _).coord u) f β (x ∘ Sum.inl)
    simpa only [Function.comp_apply, sub_eq_add_neg] using
      nativeCenteredRetainedRead_coord_translate_of_neutral c L T a u h _ β
        (x ∘ Sum.inl) (-x (.inl ⟨0, hf⟩))
  obtain ⟨hm, B, hB⟩ := nativeCenteredRetainedRead_measurable_bounded c L T a
    ((basis _).coord u) f β
  have hmF : Measurable F := hm.comp
    (Measurable.of_eval fun i => measurable_pi_apply (Sum.inl i))
  have hInt : Integrable (F ∘ pin) U.variation := by
    rw [hF]
    exact Integrable.of_bound hmF.aestronglyMeasurable B
      (Eventually.of_forall fun x => hB (x ∘ Sum.inl))
  congr 1
  change (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; U.map pin]) =
    ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; U]
  rw [VectorMeasure.integral_map hpin hmF.aestronglyMeasurable hInt]
  change (∫ᵛ x, (F ∘ pin) x ∂[ContinuousLinearMap.mul ℝ ℂ; U]) = _
  rw [hF]

/-- Moving the pin of an ordinary coefficient preserves the spatial
test pointwise and cannot increase the signed variation bound. -/
theorem ordinaryJetMass_firstPinned_le {f : ℕ} (hf : 0 < f)
    (T κ ρ s r : ℝ) [Fact (0 < r*T)]
    (dirs : Fin f → List (Fin 2)) (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    ordinaryJetMass T κ ρ s r dirs (nativeOrdinaryFirstPinned hf U) ≤
      ordinaryJetMass T κ ρ s r dirs U := by
  let b : Fin f ⊕ Fin 0 := .inl ⟨0, hf⟩
  let pin := referenceUV_reanchor (G := ℝ × ℝ) b
  let W (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) := referenceUV_torusSteinerWeight (r*T) κ
    (fun i => r • x i)
  let nonemptySlots : Nonempty (Fin f ⊕ Fin 0) := ⟨b⟩
  have hm : Measurable W := (referenceUV_torusSteinerWeight_measurable (r*T) κ).comp
    (Measurable.of_eval fun i => (measurable_pi_apply i).const_smul r)
  have hpin : Measurable pin := referenceUV_reanchor_measurable b
  have hw (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) : W (pin x) = W x := by
    let y := fun i => r • x i
    refine Eq.trans ?_ (referenceUV_torusSteinerWeight_wrap (r*T) κ b y)
    unfold W referenceUV_torusSteinerWeight
    apply congrArg (ENNReal.ofReal ∘ referenceUV_steinerTupleWeight κ)
    funext i
    change referenceUV_toSquareTorus (r*T) (r • (x i - x b)) =
      referenceUV_toSquareTorus (r*T) (referenceUV_wrapReanchor (r*T) b y i)
    rw [smul_sub, referencePlanar_toSquareTorus_sub]
    exact (referenceUV_squareCellLift_quotient (r*T) _).symm
  unfold ordinaryJetMass
  refine mul_le_mul' le_rfl ?_
  change (∫⁻ x, W x ∂(U.map pin).variation) ≤ ∫⁻ x, W x ∂U.variation
  refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans_eq ?_
  rw [lintegral_map hm hpin]
  exact lintegral_congr hw

private theorem nativeOrdinaryFirstPinned_hasSum {I : Type*} (f : I → ℕ)
    (hf : ∀ l, 0 < f l ∧ Even (f l)) (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (β : ∀ l, Fin (f l) → Bool × Bool)
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hFinite : ∀ l, IsFiniteMeasure (U l).variation)
    (read : Alg (irDim c L) →ₗ[ℂ] ℂ) (z : ℂ)
    (h : HasSum (fun l => read (nativeOrdinaryPairedJetWord c L T a (β l) (fun _ => []) (U l))) z) :
    HasSum (fun l => read (nativeOrdinaryPairedJetWord c L T a (β l) (fun _ => [])
      (nativeOrdinaryFirstPinned (hf l).1 (U l)))) z := by
  apply h.congr_fun
  intro l
  let rowFinite := hFinite l
  rw [nativeOrdinaryPairedJetWord_nil, nativeOrdinaryPairedJetWord_nil,
    nativeCenteredPairedWord_firstPinned c L T a (hf l).1 (hf l).2]

/-- The actual depth-one carrier can be anchored at the first fermion
without increasing its mass or changing any of its receiving readouts.
The label set, arities and colours are those of the signed connected
series, including its kinetic subtraction. -/
theorem packet7R1NativeFirstInput_pinnedReadout
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ R κ : ℝ, 0 < R ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
        g ∈ Metric.ball (0 : ℂ) R →
        let G := packet7C3SelectedChart P i
        let c := packet7InitialRadius G
        let Q := packet7C3Parameters G
        let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
        let r : ℝ := 1/2
        let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
        let z := Q.scalarRatio (limitLocalValues c (V 1))
        ∃ (I : Type) (f : I → ℕ) (β : ∀ l, Fin (f l) → Bool × Bool)
          (U : ℝ → ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ),
          ∃ hf : ∀ l, 0 < f l ∧ Even (f l),
          (∀ L l, IsFiniteMeasure (U L l).variation) ∧
          (∀ L l, ∀ᵐ x ∂(U L l).variation, x (.inl ⟨0, (hf l).1⟩) = 0) ∧
          ∀ᶠ L : ℝ in atTop, ∀ hT : 0 < (c/2)*L,
            let T := (c/2)*L
            letI : Fact (0 < T) := ⟨hT⟩
            let dirs (l : I) : Fin (f l) → List (Fin 2) := fun _ => []
            nativeJetFamilyMassAt f T κ ρ r r dirs (U L) < ⊤ ∧
            ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
              (∀ Y, read (nativeReceivingLowModeProjection c L 1 Y) = read Y) →
              HasSum (fun l => read (nativeOrdinaryPairedJetWord c L T a (β l) (dirs l) (U L l)))
                (read (nativeReceivingLowModeProjection c L 1
                  (gmt20NativeShellInput Q c L z (V 1 L)))) := by
  obtain ⟨R, κ, hR, hκ, H⟩ := packet7R1NativeFirstInput_continuumReadout P ρ hρ
  refine ⟨R, κ, hR, hκ, ?_⟩
  intro i g hg G c Q a r V z
  obtain ⟨I, f, β, U, hf, hFinite, hPeriods⟩ := H i g hg
  let U' (L : ℝ) (l : I) := nativeOrdinaryFirstPinned (hf l).1 (U L l)
  have hPinned L l :
      IsFiniteMeasure (U' L l).variation ∧
        ∀ᵐ x ∂(U' L l).variation, x (.inl ⟨0, (hf l).1⟩) = 0 := by
    let _ := hFinite L l
    exact nativeOrdinaryFirstPinned_finite_and_pinned (hf l).1 (U L l)
  refine ⟨I, f, β, U', hf, fun L l => (hPinned L l).1, fun L l => (hPinned L l).2, ?_⟩
  filter_upwards [hPeriods] with L hL
  intro hT T dirs
  have hScale : 0 < r*T := mul_pos (by norm_num [r]) hT
  let periodPositive : Fact (0 < T) := ⟨hT⟩
  let scaledPeriodPositive : Fact (0 < r*T) := ⟨hScale⟩
  obtain ⟨hMass, hRead⟩ := hL hT
  refine ⟨?_, ?_⟩
  · rw [nativeJetFamilyMassAt, dite_eq_left hScale] at hMass ⊢
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun l => ?_) hMass
    simp only [nativeJetMass_zeroSources]
    exact ordinaryJetMass_firstPinned_le (hf l).1 T κ ρ r r (dirs l) (U L l)
  · intro read hInvariant
    exact nativeOrdinaryFirstPinned_hasSum f hf c L T a β (U L) (hFinite L) read _
      (hRead read hInvariant)

end TiltedIsing.Impl.Reference.Packet7R1
