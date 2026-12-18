-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeCoefficientPinning
public import TiltedIsing.Impl.Reference.NativeCoefficientFiniteMass
import TiltedIsing.Impl.Reference.NativeUVInputC3LatticeScaledRow
import Mathlib.Tactic

/-! # Sampler degree reserve for the depth-one native carrier -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.RG.Packet3
open Packet7R1 GMT20Parameters TwoBlock

private theorem bareLiftMass_of_pinnedMass
    {I : Type*} (G : AdaptedInfraredCutoffData) (j : ℕ) (n : I → ℕ)
    (T κ ρ : ℝ) (hT : 0 < T) (hκ : 0 ≤ κ)
    (U : ∀ a, VectorMeasure ((Fin (n a + 1) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ a, IsFiniteMeasure (U a).variation] (B : ℝ≥0)
    (hB : (B : ℝ) ≤ ρ)
    (hrows : ∀ x : ℝ × ℝ,
      (∑' z : ℤ × ℤ, ENNReal.ofReal (referenceUV_steinerEdgeWeight 0
        (infraredScale G.shell j • x) (infraredScale G.shell j • rgIntegerDisplacement z)) *
        ‖packet7C3NativeP G j (x - rgIntegerDisplacement z)‖ₑ) ≤ (B : ℝ≥0∞))
    (hpin : ∀ a, ∀ᵐ x ∂(U a).variation, x (.inl 0) = 0) :
    let r := infraredScale G.shell j
    let s : ℝ := 1/2
    let e := Real.sqrt s / Real.sqrt r
    let μ a := (U a).map (fun x => x ∘ Sum.inl)
    nativeJetFamilyMassAt (fun a => n a + 1) T κ ρ s s (fun _ _ => []) U < ⊤ →
      nativeJetFamilyMassAt (fun a => n a + 1) T 0 e r r (fun _ _ => [])
        (packet7C3NativeCoefficientLift G j n μ) < ⊤ := by
  intro r s e μ hU
  have hr : 0 < r := div_pos G.shell.dStar.property (by positivity)
  have hs : 0 < s := by norm_num [s]
  let scaledPeriod : Fact (0 < s*T) := ⟨mul_pos hs hT⟩
  have he : e * Real.sqrt r = Real.sqrt s :=
    div_mul_cancel₀ _ (Real.sqrt_pos.2 hr).ne'
  have hrestrict (a : I) :
      Measurable (fun x : (Fin (n a + 1) ⊕ Fin 0) → ℝ × ℝ => x ∘ Sum.inl) :=
    Measurable.of_eval fun i => measurable_pi_apply (Sum.inl i)
  have hmap (a : I) : (μ a).variation Set.univ ≤ (U a).variation Set.univ := by
    refine (Measure.le_iff.mp VectorMeasure.variation_map_le Set.univ MeasurableSet.univ).trans_eq ?_
    rw [Measure.map_apply (hrestrict a) MeasurableSet.univ,
      Set.preimage_univ]
  let finiteμ (a : I) : IsFiniteMeasure (μ a).variation :=
    ⟨(hmap a).trans_lt (measure_lt_top _ _)⟩
  have hμpin (a : I) : ∀ᵐ x ∂(μ a).variation, x 0 = 0 := by
    refine (ae_mono VectorMeasure.variation_map_le) ?_
    have hp : MeasurableSet {x : Fin (n a + 1) → ℝ × ℝ | x 0 = 0} :=
      (measurableSet_singleton (0 : ℝ × ℝ)).preimage (measurable_pi_apply 0)
    exact (ae_map_iff (hrestrict a).aemeasurable hp).mpr (hpin a)
  apply packet7C3NativeCoefficientLift_finiteMass_of_variation G j n T e
    (fun _ _ => []) μ B (mul_pos hr hT) hrows hμpin
  rw [nativeJetFamilyMassAt, dite_eq_left (mul_pos hs hT)] at hU
  let C := ENNReal.ofReal (s^2 / r^2)
  refine (ENNReal.tsum_le_tsum (g := fun a => C *
    nativeJetMass T κ ρ s s (fun _ => []) (U a)) fun a => ?_).trans_lt ?_
  · have hweight : (U a).variation Set.univ ≤
        ∫⁻ x, referenceUV_torusSteinerWeight (s*T) κ (fun i => s • x i) ∂(U a).variation := by
      rw [← lintegral_one]
      exact lintegral_mono fun _ => referenceUV_torusSteinerWeight_one_le _ _ hκ _
    simp only [ordinaryJetOrder, List.length_nil, Finset.sum_const_zero, pow_zero, mul_one,
      nativeJetMass_zeroSources, ordinaryJetMass]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    apply mul_le_mul'
    · apply ENNReal.ofReal_le_ofReal
      rw [← mul_pow, mul_assoc (B : ℝ), he]
      have hEq : s^2 / r^2 * (ρ^(n a+1) * (Real.sqrt s)^(n a+1) / s^2) =
          (ρ * Real.sqrt s)^(n a+1) / r^2 := by
        rw [mul_pow]
        field_simp
      rw [hEq]
      gcongr
    · exact (hmap a).trans hweight
  · rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU

private theorem bareRow_transport {d f : ℕ} (hd : 0 < d) (hf : 0 < f) (h : d = f)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    let V : VectorMeasure ((Fin d ⊕ Fin 0) → ℝ × ℝ) ℂ := h.symm ▸ U
    (IsFiniteMeasure V.variation ↔ IsFiniteMeasure U.variation) ∧
    ((∀ᵐ x ∂V.variation, x (.inl ⟨0, hd⟩) = 0) ↔
      (∀ᵐ x ∂U.variation, x (.inl ⟨0, hf⟩) = 0)) := by
  subst f
  exact ⟨Iff.rfl, Iff.rfl⟩

private theorem bareRow_transport_mass {d f : ℕ} (h : d = f)
    (T κ ρ s : ℝ) [Fact (0 < s*T)]
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    let V : VectorMeasure ((Fin d ⊕ Fin 0) → ℝ × ℝ) ℂ := h.symm ▸ U
    nativeJetMass T κ ρ s s (fun _ => []) V = nativeJetMass T κ ρ s s (fun _ => []) U := by
  subst f
  rfl

private theorem bareRow_transport_readout {d f : ℕ} (h : d = f)
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) (β : Fin f → Bool × Bool)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    let V : VectorMeasure ((Fin d ⊕ Fin 0) → ℝ × ℝ) ℂ := h.symm ▸ U
    nativeOrdinaryPairedJetWord c L T a (β ∘ Fin.cast h) (fun _ => []) V =
      nativeOrdinaryPairedJetWord c L T a β (fun _ => []) U := by
  subst f
  rfl

private theorem bareLiftMass_reconstruct
    (G : AdaptedInfraredCutoffData) (a : ℂ) (B : ℝ≥0) (ρ κ : ℝ)
    (hB : (B : ℝ) ≤ ρ) (hκ : 0 ≤ κ)
    (hRows : ∀ x : ℝ × ℝ,
      (∑' z : ℤ × ℤ, ENNReal.ofReal (referenceUV_steinerEdgeWeight 0
        (infraredScale G.shell 1 • x) (infraredScale G.shell 1 • rgIntegerDisplacement z)) *
        ‖packet7C3NativeP G 1 (x - rgIntegerDisplacement z)‖ₑ) ≤ (B : ℝ≥0∞)) :
    let c := packet7InitialRadius G
    let r := infraredScale G.shell 1
    let e := Real.sqrt (1/2) / Real.sqrt r
    ∀ (X : (L : ℝ) → Alg (irDim c L))
      (I : Type) (f : I → ℕ) (β : ∀ l, Fin (f l) → Bool × Bool)
      (U : ℝ → ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
      (hf : ∀ l, 0 < f l ∧ Even (f l)),
      (∀ L l, IsFiniteMeasure (U L l).variation) →
      (∀ L l, ∀ᵐ x ∂(U L l).variation, x (.inl ⟨0, (hf l).1⟩) = 0) →
      (∀ᶠ L : ℝ in atTop, ∀ hT : 0 < c/2*L,
        let T := c/2*L
        letI periodPositive : Fact (0 < T) := ⟨hT⟩
        nativeJetFamilyMassAt f T κ ρ (1/2) (1/2) (fun _ _ => []) (U L) < ⊤ ∧
        ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
          (∀ Y, read (nativeReceivingLowModeProjection c L 1 Y) = read Y) →
          HasSum (fun l => read (nativeOrdinaryPairedJetWord c L T a (β l) (fun _ => []) (U L l)))
            (read (nativeReceivingLowModeProjection c L 1 (X L)))) →
    ∃ (I : Type) (n : I → ℕ) (β : ∀ l, Fin (n l + 1) → Bool × Bool)
      (U : ℝ → ∀ l, VectorMeasure ((Fin (n l + 1) ⊕ Fin 0) → ℝ × ℝ) ℂ),
      (∀ l, Even (n l + 1)) ∧
      (∀ L l, IsFiniteMeasure (U L l).variation) ∧
      (∀ L l, ∀ᵐ x ∂(U L l).variation, x (.inl 0) = 0) ∧
      ∀ᶠ L : ℝ in atTop, ∀ hT : 0 < c/2*L,
        let T := c/2*L
        letI periodPositive : Fact (0 < T) := ⟨hT⟩
        let μ l := (U L l).map (fun x => x ∘ Sum.inl)
        nativeJetFamilyMassAt (fun l => n l + 1) T 0 e r r (fun _ _ => [])
          (packet7C3NativeCoefficientLift G 1 n μ) < ⊤ ∧
        ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
          (∀ Y, read (nativeReceivingLowModeProjection c L 1 Y) = read Y) →
          HasSum (fun l => read (nativeOrdinaryPairedJetWord c L T a (β l)
            (fun _ => []) (U L l)))
            (read (nativeReceivingLowModeProjection c L 1
              (X L))) := by
  intro c r e X I f β U hf hFinite hpin hPeriods
  let n (a : I) := f a - 1
  have hn (a : I) : n a + 1 = f a := by
    have := (hf a).1
    dsimp [n]
    omega
  let U' (L : ℝ) (a : I) : VectorMeasure ((Fin (n a + 1) ⊕ Fin 0) → ℝ × ℝ) ℂ :=
    (hn a).symm ▸ U L a
  have hFinite' L l : IsFiniteMeasure (U' L l).variation :=
    (bareRow_transport (Nat.zero_lt_succ _) (hf l).1 (hn l) (U L l)).1.mpr (hFinite L l)
  have hpin' L l : ∀ᵐ x ∂(U' L l).variation, x (.inl 0) = 0 :=
    (bareRow_transport (Nat.zero_lt_succ _) (hf l).1 (hn l) (U L l)).2.mpr (hpin L l)
  refine ⟨I, n, fun l => β l ∘ Fin.cast (hn l), U', fun l => (hn l).symm ▸ (hf l).2,
    hFinite', hpin', ?_⟩
  filter_upwards [hPeriods] with L hL
  intro hT T μ
  let periodPositive : Fact (0 < T) := ⟨hT⟩
  let finite (l : I) := hFinite' L l
  obtain ⟨hMass, hRead⟩ := hL hT
  change nativeJetFamilyMassAt f T κ ρ (1/2) (1/2) (fun _ _ => []) (U L) < ⊤ at hMass
  have hMass' : nativeJetFamilyMassAt (fun l => n l + 1) T κ ρ (1/2) (1/2)
      (fun _ _ => []) (U' L) < ⊤ := by
    have hScale : 0 < (1/2 : ℝ) * T := mul_pos (by norm_num) hT
    let scaledPeriod : Fact (0 < (1/2 : ℝ) * T) := ⟨hScale⟩
    simp only [nativeJetFamilyMassAt, dite_eq_left hScale, nativeJetFamilyMass] at hMass ⊢
    exact lt_of_le_of_lt (ENNReal.tsum_le_tsum fun l =>
      (bareRow_transport_mass (hn l) T κ ρ (1/2) (U L l)).le) hMass
  refine ⟨?_, ?_⟩
  · apply bareLiftMass_of_pinnedMass G 1 n T κ ρ hT hκ (U' L) B hB
      _ (hpin' L) hMass'
    exact hRows
  · intro read hInvariant
    let target := read (nativeReceivingLowModeProjection c L 1
      (X L))
    let row l := nativeOrdinaryPairedJetWord c L T a (β l) (fun _ => []) (U L l)
    have hSum : HasSum (fun l => read (row l)) target := hRead read hInvariant
    change HasSum _ target
    refine hSum.congr_fun fun l => ?_
    exact congrArg read (bareRow_transport_readout (hn l) c L T a (β l) (U L l))

/-- The actual depth-one pinned continuum rows give an eventually finite
P-composed coefficient family. The input degree reserve is uniform over the
selected charts. The output radius and degree weight convert its engineering
factor to physical shell units. -/
theorem packet7R1NativeFirstInput_liftMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ R : ℝ, 0 < R ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
        g ∈ Metric.ball (0 : ℂ) R →
        let G := packet7C3SelectedChart P i
        let c := packet7InitialRadius G
        let r := infraredScale G.shell 1
        let e := Real.sqrt (1/2) / Real.sqrt r
        let Q := packet7C3Parameters G
        let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
        let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
        let z := Q.scalarRatio (limitLocalValues c (V 1))
        ∃ (I : Type) (n : I → ℕ) (β : ∀ l, Fin (n l + 1) → Bool × Bool)
          (U : ℝ → ∀ l, VectorMeasure ((Fin (n l + 1) ⊕ Fin 0) → ℝ × ℝ) ℂ),
          (∀ l, Even (n l + 1)) ∧
          (∀ L l, IsFiniteMeasure (U L l).variation) ∧
          (∀ L l, ∀ᵐ x ∂(U L l).variation, x (.inl 0) = 0) ∧
          ∀ᶠ L : ℝ in atTop, ∀ hT : 0 < c/2*L,
            let T := c/2*L
            letI periodPositive : Fact (0 < T) := ⟨hT⟩
            let μ l := (U L l).map (fun x => x ∘ Sum.inl)
            nativeJetFamilyMassAt (fun l => n l + 1) T 0 e r r (fun _ _ => [])
              (packet7C3NativeCoefficientLift G 1 n μ) < ⊤ ∧
            ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
              (∀ Y, read (nativeReceivingLowModeProjection c L 1 Y) = read Y) →
              HasSum (fun l => read (nativeOrdinaryPairedJetWord c L T a (β l)
                (fun _ => []) (U L l)))
                (read (nativeReceivingLowModeProjection c L 1
                  (gmt20NativeShellInput Q c L z (V 1 L)))) := by
  obtain ⟨B', hB', κ', hκ', hSample⟩ := nativeUVC3_f54ScaledRow_bound
  let B := B'.toNNReal
  let ρ := max 1 (B : ℝ)
  obtain ⟨R, κ, hR, hκ, H⟩ := packet7R1NativeFirstInput_pinnedReadout P ρ (le_max_left _ _)
  refine ⟨R, hR, ?_⟩
  intro i g hg G c r e Q a V z
  obtain ⟨I, f, β, U, hf, hFinite, hpin, hPeriods⟩ := H i g hg
  refine bareLiftMass_reconstruct G a B ρ κ (le_max_right _ _) hκ.le ?_
    (fun L => gmt20NativeShellInput Q c L z (V 1 L)) I f β U hf hFinite hpin hPeriods
  intro x
  simpa only [B, ENNReal.coe_toNNReal hB', packet7C3NativeP] using
    hSample G 1 0 le_rfl hκ'.le x

end TiltedIsing.Impl.Reference
