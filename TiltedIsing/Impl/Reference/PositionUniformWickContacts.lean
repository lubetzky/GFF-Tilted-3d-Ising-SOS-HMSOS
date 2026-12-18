-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionOrdinaryWickSeriesLimit
import TiltedIsing.Impl.Reference.PositionUniformSubsetContact
import TiltedIsing.Impl.Reference.PositionUniformContactSeries
import TiltedIsing.Impl.Reference.PositionShellMassLimit
import Mathlib.Tactic

/-! # Uniform comparison of the signed ordinary Wick contact series -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- With a common incoming engineering budget, all contracted ordinary
Taylor contacts compare on the same period filter and coupling family. -/
theorem selectedPositionOrdinaryWickContacts_sub_tendsto_of_varyingCoupling
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ∀ κ κ', 0 < κ → κ < κ' → κ' ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (hDirs : ∀ n l k, (labels.directions n l k).length ≤ 2)
        (U : NativePositionWords labels) [∀ n l, IsFiniteMeasure (U n l).variation]
        (a A : ℝ), 0 < a → 0 < A →
        a + 4 * Real.sqrt Γ ≤ A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      let price (n : Fin 2) (l : I n) :=
        ENNReal.ofReal (A^(labels.degree n l) * (Real.sqrt R)^(labels.degree n l) *
          R^(ordinaryJetOrder (labels.directions n l)) / R^2) *
        ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U n l).variation
      (∑' l, price 0 l) < ⊤ → ENNReal.ofReal θ * (∑' l, price 0 l) ≤ 1/2 →
      (∀ l, (∫⁻ y, referencePlanar_steinerWeight κ' (R • y) ∂(U 0 l).variation) < ⊤) →
      ∀ (lab : NativePositionLocalLabel 0)
        {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
        (side : ι → Ioi (0 : ℝ)) (g : ι → ℂ),
      Tendsto (fun a => (side a).val) l atTop →
      (∀ a, ‖nativeStepRatio D (g a) j‖ ≤ 1/2) →
      (∀ a, ‖(nativeDivisor D (g a) (j+1))⁻¹‖ ≤ 2) →
      Tendsto (fun a : ι =>
        let L := side a
        haveI : Fact (0 < packet7InitialRadius D / 2 * L.val) :=
          ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        haveI : Fact (0 < R * (packet7InitialRadius D / 2 * L.val)) :=
          ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
        (∑' r : ℕ, ∑' p : NativePositionShellTuple I 0 r, ∑' K,
          nativePositionConnectedContactRowT labels D (g a) j L.val lab U p K) -
        (∑' r : ℕ, ∑' p : NativePositionShellTuple I 0 r,
          ∑' K : {K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
              (fun k => labels.colors _ (p k)) // 0 < K.pairs},
            let dirs := fun k => labels.directions _ (p k)
            nativePositionContactAmplitude (K.val.trim dirs (nativePositionSourceDegree_le 0))
              nativePositionTrimGeometryP K.val.colors (nativeDivisor D (g a) (j+1))
              (K.val.coefficient (nativePositionShellGeometryP D (g a) j) 0 dirs
                (nativePositionTupleSource (m := 0) (r := r)) (fun k => U _ (p k)) (fun _ => 1)
                (((r+1 : ℕ) : ℂ)⁻¹)) lab)) l (𝓝 0) := by
  classical
  obtain ⟨θ, Γ, N, κe, hθ, hΓ, _, hκe, hEngine⟩ :=
    selectedPositionUndividedTuple_engineeringMass_le P
  obtain ⟨κl, hκl, hLimit⟩ := selectedPositionRetainedSubset_ordinaryContact_tendsto_of_varyingCoupling P
  obtain ⟨κp, hκp, hPoint⟩ := selectedPositionRetainedSubset_ordinaryContact_tendsto P
  refine ⟨θ, Γ, min κe (min κl κp), hθ, hΓ, lt_min hκe (lt_min hκl hκp), ?_⟩
  intro i j D R κ κ' hκ hReserve hcap I labels hDirs U _ a A ha hA hRes hRes' hGram
    price hFin hSmall hStrong lab ι l _ _ side g hSide hz hζ
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let C := (4 : ℝ≥0∞) * (24 * (1 + 2 * ENNReal.ofReal (1/R))) *
    ENNReal.ofReal ((min ((a * Real.sqrt R)^2) ((a * Real.sqrt R)^4) * min 1 R)⁻¹)
  let M (r : ℕ) (p : NativePositionShellTuple I 0 r) :=
    (if r = 0 then C * (ENNReal.ofReal N * ENNReal.ofReal (R^2))
      else C * ENNReal.ofReal (R^2) * ENNReal.ofReal θ^r) * ∏ k, price _ (p k)
  have hM : (∑' r, ∑' p, M r p) < ⊤ :=
    nativePositionWickEnvelope_tsum_lt_top 0 price (ENNReal.ofReal θ) _ _
      ENNReal.ofReal_lt_top (by dsimp [C]; finiteness) (by dsimp [C]; finiteness)
      hFin hFin hSmall
  let Tuple := NativePositionShellTuple I 0
  let Subset (r : ℕ) (p : Tuple r) := {K : NativePositionRetainedSubset
    (fun k => labels.degree _ (p k)) (fun k => labels.colors _ (p k)) // 0 < K.pairs}
  let rowT (g : ℂ) (L : {L : ℝ // 0 < L}) (r : ℕ) (p : Tuple r) (K : Subset r p) :=
    haveI : Fact (0 < packet7InitialRadius D / 2 * L.val) :=
      ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
    haveI : Fact (0 < R * (packet7InitialRadius D / 2 * L.val)) := ⟨mul_pos hR Fact.out⟩
    nativePositionConnectedContactRowT labels D g j L.val lab U p K
  let rowP (g : ℂ) (r : ℕ) (p : Tuple r) (K : Subset r p) :=
    let dirs := fun k => labels.directions _ (p k)
    nativePositionContactAmplitude (K.val.trim dirs (nativePositionSourceDegree_le 0))
      nativePositionTrimGeometryP K.val.colors (nativeDivisor D g (j+1))
      (K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs nativePositionTupleSource
        (fun k => U _ (p k)) (fun _ => 1) (((r+1 : ℕ) : ℂ)⁻¹)) lab
  have hTor (g : ℂ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
      (hζ : ‖(nativeDivisor D g (j+1))⁻¹‖ ≤ 2)
      (L : {L : ℝ // 0 < L}) (r : ℕ) (p : Tuple r) :
      (∑' K, ‖rowT g L r p K‖ₑ) ≤ M r p := by
    have hcap := hReserve.le.trans hcap
    let T := packet7InitialRadius D / 2 * L.val
    have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) L.property
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    let priceT (n : Fin 2) (l : I n) :=
      ENNReal.ofReal (A^(labels.degree n l) * (Real.sqrt R)^(labels.degree n l) *
        R^(ordinaryJetOrder (labels.directions n l)) / R^2) *
      ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂(U n l).variation
    have hLe (n : Fin 2) (l : I n) : priceT n l ≤ price n l := by
      letI : Nonempty (Fin (labels.degree n l) ⊕ Fin n.val) := ⟨.inl ⟨0, labels.positive n l⟩⟩
      exact mul_le_mul' le_rfl (lintegral_mono fun y =>
        referencePlanar_torusSteinerWeight_le_planar (R*T) κ hκ.le (R • y))
    have hB := hEngine i g j hz L.property κ hκ.le (hcap.trans (min_le_left _ _))
      labels hDirs U a A ha.le hA hRes hRes' hGram p
    refine (nativePositionOrdinaryWickContact_enorm_le_undividedMass labels D g j L.val
      κ a hκ ha U lab p).trans ?_
    let ζ := nativeDivisor D g (j+1)
    let Cg := max ‖ζ⁻¹‖ₑ ‖ζ⁻¹ ^ (2 : ℕ)‖ₑ *
      (24 * (1 + 2 * ENNReal.ofReal (1/R))) *
      ENNReal.ofReal ((min ((a * Real.sqrt R)^2) ((a * Real.sqrt R)^4) * min 1 R)⁻¹)
    change Cg * nativePositionUndividedTupleEngineeringMass labels D g j L.val κ a U p ≤ M r p
    have hz₁ : ‖ζ⁻¹‖ₑ ≤ 4 := by
      rw [← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal hζ).trans (by norm_num)
    have hz₂ : ‖ζ⁻¹ ^ (2 : ℕ)‖ₑ ≤ 4 := by
      rw [← ofReal_norm, norm_pow]
      exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hζ 2)).trans (by norm_num)
    have hCg : Cg ≤ C :=
      mul_le_mul' (mul_le_mul' (max_le hz₁ hz₂) le_rfl) le_rfl
    refine (mul_le_mul' hCg le_rfl).trans ?_
    by_cases hr : r = 0
    · subst r
      simpa only [M, ite_true, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, mul_assoc]
        using mul_le_mul' (show C ≤ C from le_rfl)
          ((hB.2.1 rfl).trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hLe _ _))))
    · simpa only [M, ite_eq_right hr, mul_assoc] using mul_le_mul' (show C ≤ C from le_rfl)
        ((hB.2.2 (Nat.pos_of_ne_zero hr)).trans
          (mul_le_mul' le_rfl (Finset.prod_le_prod fun k _ => hLe _ _)))
  have hZero (r : ℕ) (k : Fin (r+1)) : nativePositionTupleSector 0 k = 0 := by
    cases k using Fin.cases <;> rfl
  have hStrong' (n : Fin 2) (a : I n) (hn : n = 0) :
      (∫⁻ y, referencePlanar_steinerWeight κ' (R • y) ∂(U n a).variation) < ⊤ := by
    subst n
    exact hStrong a
  have hWin (r : ℕ) (p : Tuple r) (k : Fin (r+1)) :
      (∫⁻ y, referencePlanar_steinerWeight κ' (R • y) ∂(U _ (p k)).variation) < ⊤ := by
    exact hStrong' _ _ (hZero r k)
  have hSlots (r : ℕ) (p : Tuple r) (k : Fin (r+1)) :
      Nonempty (Fin (labels.degree _ (p k)) ⊕ Fin (nativePositionTupleSector 0 k).val) :=
    ⟨.inl ⟨0, labels.positive _ (p k)⟩⟩
  have hScale (g : ℂ) (r : ℕ) : (fun k : Fin (r+1) =>
      if nativePositionTupleSector 0 k = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹) =
      (fun _ => 1) := funext fun k => ite_eq_left (hZero r k)
  have hPlanar (g : ℂ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
      (hζ : ‖(nativeDivisor D g (j+1))⁻¹‖ ≤ 2) (r : ℕ) (p : Tuple r) :
      (∑' K, ‖rowP g r p K‖ₑ) ≤ M r p := by
    letI := comap_val_atTop_neBot
    have h (K : Subset r p) := hPoint i g j hz K.val 0 (fun k => labels.directions _ (p k))
      (fun k x => hDirs _ _ x) (fun k => labels.even _ (p k)) (hSlots r p)
      (nativePositionTupleSource (m := 0) (r := r)) (fun k => U _ (p k)) (fun _ => 1) (((r+1 : ℕ) : ℂ)⁻¹)
      (nativeDivisor D g (j+1)) lab κ hκ.le
      (hReserve.le.trans (hcap.trans ((min_le_right _ _).trans (min_le_right _ _))))
      (fun k => (lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter κ' κ
        hReserve.le (R • x)).trans_lt (hWin r p k))
    have hRow (K : Subset r p) : Tendsto (fun L => ‖rowT g L r p K‖ₑ)
        (comap Subtype.val atTop) (𝓝 ‖rowP g r p K‖ₑ) := by
      simpa only [rowT, rowP, nativePositionConnectedContactRowT, ite_true, hScale] using (h K).enorm
    refine le_of_tendsto' (x := comap (Subtype.val : {L : ℝ // 0 < L} → ℝ) atTop) (f := fun L => ∑' K, ‖rowT g L r p K‖ₑ) ?_
      (fun L => hTor g hz hζ L r p)
    simpa only [tsum_fintype] using tendsto_finsetSum Finset.univ (fun K _ => hRow K)
  refine nativePositionContactSeries_sub_tendsto_of_tupleEnvelope
    (fun a => rowT (g a) (side a)) (fun a => rowP (g a)) M hM
    (Eventually.of_forall fun a r p => ⟨hTor (g a) (hz a) (hζ a) (side a) r p,
      hPlanar (g a) (hz a) (hζ a) r p⟩) ?_
  intro r p K
  have h := hLimit i j K.val 0 (fun k => labels.directions _ (p k)) (fun k x => hDirs _ _ x)
    (nativePositionTupleSource (m := 0) (r := r)) (hSlots r p) (fun k => labels.even _ (p k)) (fun k => U _ (p k))
    (fun _ => 1) (((r+1 : ℕ) : ℂ)⁻¹) lab κ κ' hκ.le hReserve
    (hcap.trans ((min_le_right _ _).trans (min_le_left _ _))) (hWin r p)
    side g (fun a => nativeDivisor D (g a) (j+1)) hSide hz hζ
  simpa only [rowT, rowP, nativePositionConnectedContactRowT, ite_true, hScale] using h

end TiltedIsing.Impl.Reference.Packet7R1
