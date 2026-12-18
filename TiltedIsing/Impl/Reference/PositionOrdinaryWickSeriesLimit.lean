-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionOrdinaryWickContactLimit
public import TiltedIsing.Impl.Reference.PositionCarryContactLimit
import TiltedIsing.Impl.Reference.PositionContactSeriesLimit
import TiltedIsing.Impl.Reference.PositionShellMassLimit
import Mathlib.Tactic

/-! # The signed ordinary Wick contact series on fixed plane words -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The actual ordinary Wick contact series on fixed plane words converges
to the sum of the corresponding plane amplitudes with the same divisor
and tuple factors. This includes the proper unary contractions. -/
theorem selectedPositionOrdinaryWickContacts_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ κ, 0 < κ → κ ≤ κ₀ →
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
      ∀ lab : NativePositionLocalLabel 0,
      Tendsto (fun L : {L : ℝ // 0 < L} =>
        haveI : Fact (0 < packet7InitialRadius D / 2 * L.val) :=
          ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        haveI : Fact (0 < R * (packet7InitialRadius D / 2 * L.val)) :=
          ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
        ∑' r : ℕ, ∑' p : NativePositionShellTuple I 0 r, ∑' K,
          nativePositionConnectedContactRowT labels D g j L.val lab U p K)
        (comap Subtype.val atTop)
        (𝓝 (∑' r : ℕ, ∑' p : NativePositionShellTuple I 0 r,
          ∑' K : {K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
              (fun k => labels.colors _ (p k)) // 0 < K.pairs},
            let dirs := fun k => labels.directions _ (p k)
            nativePositionContactAmplitude (K.val.trim dirs (nativePositionSourceDegree_le 0))
              nativePositionTrimGeometryP K.val.colors (nativeDivisor D g (j+1))
              (K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs nativePositionTupleSource
                (fun k => U _ (p k)) (fun _ => 1) (((r+1 : ℕ) : ℂ)⁻¹)) lab)) := by
  classical
  obtain ⟨θ, Γ, N, κe, hθ, hΓ, hN, hκe, hEngine⟩ :=
    selectedPositionUndividedTuple_engineeringMass_le P
  obtain ⟨κl, hκl, hLimit⟩ := selectedPositionRetainedSubset_ordinaryContact_tendsto P
  refine ⟨θ, Γ, min κe κl, hθ, hΓ, lt_min hκe hκl, ?_⟩
  intro i g j D R hz κ hκ hcap I labels hDirs U _ a A ha hA hRes hRes' hGram price hFin hSmall lab
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let ζ := nativeDivisor D g (j+1)
  let C := max ‖ζ⁻¹‖ₑ ‖ζ⁻¹ ^ (2 : ℕ)‖ₑ *
    (24 * (1 + 2 * ENNReal.ofReal (1/R))) *
    ENNReal.ofReal ((min ((a * Real.sqrt R)^2) ((a * Real.sqrt R)^4) * min 1 R)⁻¹)
  let M (r : ℕ) (p : NativePositionShellTuple I 0 r) :=
    (if r = 0 then C * (ENNReal.ofReal N * ENNReal.ofReal (R^2))
      else C * ENNReal.ofReal (R^2) * ENNReal.ofReal θ^r) * ∏ k, price _ (p k)
  have hM : (∑' r, ∑' p, M r p) < ⊤ :=
    nativePositionWickEnvelope_tsum_lt_top 0 price (ENNReal.ofReal θ) _ _
      ENNReal.ofReal_lt_top (by dsimp [C]; finiteness) (by dsimp [C]; finiteness)
      hFin hFin hSmall
  refine nativePositionContactSeries_tendsto_of_tupleEnvelope _ _ M hM
    (Eventually.of_forall fun L r p => ?_) (fun r p K => ?_)
  · let T := packet7InitialRadius D / 2 * L.val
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
    change C * nativePositionUndividedTupleEngineeringMass labels D g j L.val κ a U p ≤ M r p
    by_cases hr : r = 0
    · subst r
      simpa only [M, ite_true, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, mul_assoc]
        using mul_le_mul' (show C ≤ C from le_rfl)
          ((hB.2.1 rfl).trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hLe _ _))))
    · simpa only [M, ite_eq_right hr, mul_assoc] using mul_le_mul' (show C ≤ C from le_rfl)
        ((hB.2.2 (Nat.pos_of_ne_zero hr)).trans
          (mul_le_mul' le_rfl (Finset.prod_le_prod fun k _ => hLe _ _)))
  · have hMass (n : Fin 2) (l : I n) (hn : n = 0) :
      (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U n l).variation) < ⊤ := by
      subst n
      have hl := ENNReal.ne_top_of_tsum_ne_top hFin.ne l
      refine lt_top_iff_ne_top.mpr fun ht => hl ?_
      dsimp only [price]
      rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    have hZero (k : Fin (r+1)) : nativePositionTupleSector 0 k = 0 := by
      cases k using Fin.cases <;> rfl
    let dirs := fun k : Fin (r+1) => labels.directions _ (p k)
    let keep : Fin 0 → Σ k : Fin (r+1), Fin (nativePositionTupleSector 0 k).val :=
      nativePositionTupleSource (m := 0) (r := r)
    have hWin (k : Fin (r+1)) :=
      hMass (nativePositionTupleSector 0 k) (p k) (hZero k)
    have hSlots (k : Fin (r+1)) :
        Nonempty (Fin (labels.degree _ (p k)) ⊕ Fin (nativePositionTupleSector 0 k).val) :=
      ⟨.inl ⟨0, labels.positive _ (p k)⟩⟩
    have hDir (k : Fin (r+1)) (x : Fin (labels.degree _ (p k))) :
        (dirs k x).length ≤ 2 := hDirs _ _ x
    have hLim := hLimit i g j hz K.val 0 dirs hDir (fun k => labels.even _ (p k))
      hSlots keep (fun k => U _ (p k)) (fun _ => 1) (((r+1 : ℕ) : ℂ)⁻¹) ζ lab
      κ hκ.le (hcap.trans (min_le_right _ _)) hWin
    have hScale : (fun k : Fin (r+1) =>
        if nativePositionTupleSector 0 k = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹) =
        (fun _ => 1) := funext fun k => ite_eq_left (hZero k)
    simpa only [nativePositionConnectedContactRowT, ite_true, hScale] using hLim

/-- The full signed ordinary contact series agrees with the plane
extraction in the limit when the relevant incoming rows are coincidence
atoms. After a plane shell this follows from the outgoing label construction. -/
theorem selectedPositionOrdinaryTaylorContacts_tendsto_of_relevant_atoms
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ κ, 0 < κ → κ ≤ κ₀ →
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
      (∀ l : I 0, ¬ NativePositionIrrelevantLabel labels 0 l →
        ∃ c, U 0 l = VectorMeasure.dirac 0 c) →
      ∀ lab : NativePositionLocalLabel 0,
      Tendsto (fun L : {L : ℝ // 0 < L} =>
        haveI : Fact (0 < packet7InitialRadius D / 2 * L.val) :=
          ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        haveI : Fact (0 < R * (packet7InitialRadius D / 2 * L.val)) :=
          ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
        nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L.val)
          (nativePositionTrimGeometryT (packet7InitialRadius D / 2 * L.val) R
            (inv_pos.mpr (pow_pos zero_lt_two _))) (nativeDivisor D g j)
          (nativeDivisor D g (j+1)) U 0 lab)
        (comap Subtype.val atTop)
        (𝓝 (nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
          nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) U 0 lab)) := by
  classical
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hWick⟩ := selectedPositionOrdinaryWickContacts_tendsto P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap I labels hDirs U _ a A ha hA hRes hRes' hGram price hFin hSmall
    hAtoms lab
  have hLim := hWick i g j hz κ hκ hcap labels hDirs U a A ha hA hRes hRes' hGram hFin
    hSmall lab
  have h := nativePositionShellTaylorContacts_tendsto_of_relevant_atoms_and_wick
    labels D g j U 0 lab _ hAtoms hLim
  have hZero (r : ℕ) (k : Fin (r+1)) : nativePositionTupleSector 0 k = 0 := by
    cases k using Fin.cases <;> rfl
  simpa only [nativePositionShellTaylorContacts, ite_true, hZero] using h

end TiltedIsing.Impl.Reference.Packet7R1
