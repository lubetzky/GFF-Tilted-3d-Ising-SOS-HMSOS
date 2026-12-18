-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneMarkedTaylorContact
public import TiltedIsing.Impl.Reference.NativeMarkedContactComparison
import all TiltedIsing.Impl.Reference.NativeMarkedContactComparison
import TiltedIsing.Impl.Reference.NativeCenteredProbeLimit
import TiltedIsing.Impl.Reference.PositionPlaneTrack

/-! # Signed marked contact convergence from the incoming shell comparison -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The signed plane Taylor contact gives the actual native probe limit when
the incoming comparison and the finite-period corner bound hold. -/
theorem selectedPositionMarkedPair_tendsto_plane_of_incomingComparison
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (w : ℤˣ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := (packet7InitialRadius D/2)*L
      ‖nativeStepRatio D g j‖ ≤ 1/2 → nativeDivisor D g (j+1) ≠ 0 →
      ‖(nativeDivisor D g j)⁻¹‖ ≤ 17/16 → ‖(nativeDivisor D g (j+1))⁻¹‖ ≤ 17/16 →
      ∀ (κ ρ : ℝ), 0 < κ → κ ≤ κ₀ → 20*Real.sqrt Γ ≤ ρ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I),
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      ∀ (U : ∀ L, NativePositionPeriodWords labels (T L) κ ρ R)
        (plane : NativePositionPlaneWords labels κ ρ R) (hκ : 0 ≤ κ),
      (nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R
        (labels.directions 0) (plane 0).val).toReal < 1/(4*θ) →
      let V (L : ℝ) := nativePositionPlaneWordsAtPeriod labels (T L) κ ρ R hκ plane
      Tendsto (fun L => ∑ m, nativeJetFamilyRealNorm m.val (labels.degree m) (T L) κ ρ R R
        (labels.directions m) (U L m - V L m)) atTop (𝓝 0) →
      let l := comap Subtype.val atTop (α := {L : ℝ // 0 < L})
      let contact (Y : ℝ → NativePositionWords labels) (L : {L : ℝ // 0 < L}) :=
        haveI : Fact (0 < T L.val) := ⟨mul_pos ((packet7C3_selectedTopCarrier D).1) L.property⟩
        haveI : Fact (0 < R*T L.val) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
        nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L.val)
          (nativePositionTrimGeometryT (T L.val) R (inv_pos.mpr (pow_pos zero_lt_two _)))
          (nativeDivisor D g j) (nativeDivisor D g (j+1)) (Y L.val) 1
            (nativePositionLocalPairColors (decide (w = 1)))
      let raw (L : ℝ) : NativePositionWords labels := fun m => (U L m).val
      let v := nativePositionPlaneMarkedTaylorContact labels D g j
        (fun m => (plane m).val) (nativePositionLocalPairColors (decide (w = 1)))
      Tendsto (contact raw) l (𝓝 v) ∧
        ∀ (x : ∀ L, Alg (irDim (packet7InitialRadius D) L)) {B : ℝ≥0∞}, B ≠ ⊤ →
        let mass (L : {L : ℝ // 0 < L}) (a : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
          have hT : 0 < T L.val := mul_pos (packet7C3_selectedTopCarrier D).1 L.property
          have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
          haveI : Fact (0 < T L.val) := ⟨hT⟩
          haveI : Fact (0 < R*T L.val) := ⟨mul_pos hR hT⟩
          haveI : Fact (0 < (R/2)*T L.val) := ⟨mul_pos (half_pos hR) hT⟩
          let out := nativePositionShellWordLabels labels nativePositionLocalWordLabels
          nativeJetMass (T L.val) κ ρ (R/2) (R/2) (out.directions 1 a)
            (nativePositionColumnRowsT labels D g w j L.val (raw L.val) (x L.val) 1 a)
        let N L := ∑' a : {a : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
          ∀ b : NativePositionLocalLabel 1, a ≠ .contact b}, mass L a.val
        (∀ᶠ L in l, N L ≤ B ∧ (∑' a, mass L a) ≤
          (1 + ENNReal.ofReal (12 * (Real.pi / (T L.val * (R/2))))) * N L) →
        Tendsto (fun L => nativeOutgoingProbe D g w L (j+1) (nativeReceivingTransfer D g L j (x L)))
          atTop (𝓝 (v / nativeSourceUnitAtomAmplitude D g (j+1))) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hLip⟩ :=
    selectedPositionTorusShell_lipschitz_of_planeActivity_and_comparison P
  obtain ⟨θP, ΓP, κP, hθP, hΓP, hκP, hFixed⟩ := selectedPositionMarkedTaylorContacts_tendsto_plane P
  refine ⟨max θ θP, max Γ ΓP, min κ₀ κP, hθ.trans_le (le_max_left _ _),
    hΓ.trans (le_max_left _ _), lt_min hκ₀ hκP, ?_⟩
  intro i g j w D R T hz hζ hd hd' κ ρ hκ hcap hρΓ I labels hDirs U plane hκ' hOrd
    V hCmp l contact raw v
  let Δ (L : ℝ) := ∑ m : Fin 2, nativeJetFamilyRealNorm m.val (labels.degree m) (T L) κ ρ R R
    (labels.directions m) (U L m - V L m)
  have hρLip : 20*Real.sqrt Γ ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left _ _)) (by norm_num)).trans hρΓ
  have hρP : 20*Real.sqrt ΓP ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right _ _)) (by norm_num)).trans hρΓ
  have hρ : 0 < ρ := (mul_pos (by norm_num) (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le hρLip
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let Y : NativePositionWords labels := fun m => (plane m).val
  let A := (24/25 : ℝ)*ρ
  let p := A/2
  let d (m : Fin 2) := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
  let E (m : Fin 2) := nativeJetPlaneFamilyMass (labels.degree m) κ A R R
    (labels.directions m) (fun t => d m^(labels.degree m t/2) • Y m t)
  let M (m : Fin 2) := nativeJetPlaneFamilyMass (labels.degree m) κ ρ R R (labels.directions m) (Y m)
  have hM (m : Fin 2) : M m < ⊤ := (plane m).property
  obtain ⟨hA, _, _, ⟨_, hGram⟩, hDegree⟩ :=
    nativePositionShell_degree_reserves_of_inverse_divisor_guard ρ ΓP hΓP hρP _ _ hd hd'
  change 0 < A at hA
  have hPrice (m : Fin 2) : E m ≤ M m := by
    apply plane_degreeReserve labels m κ ρ R A hA.le
    by_cases hm : m = 0
    · simp only [d, hm, ite_true, norm_one, Real.sqrt_one, mul_one]
      dsimp only [A]
      linarith only [hρ]
    · simpa only [d, hm, ite_false] using hDegree
  have hWin (m : Fin 2) (t : I m) :
      (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(Y m t).variation) < ⊤ := by
    apply nativePositionPlane_integral_lt_top_of_mass labels κ ρ R hρ hR m Y _ t
    rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
    exact hM m
  let (m : Fin 2) (t : I m) : IsFiniteMeasure (Y m t).variation := by
    let : Nonempty (Fin (labels.degree m t) ⊕ Fin m.val) := ⟨.inl ⟨0, labels.positive m t⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ' (R • x)).trans_lt (hWin m t)
  have hOrd' (t : ℝ) (ht : 0 < t) (hle : t ≤ max θ θP) : (M 0).toReal < 1/(4*t) := by
    exact hOrd.trans_le (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hSmall : ENNReal.ofReal θP * E 0 ≤ 1/2 := by
    refine (mul_le_mul' le_rfl (hPrice 0)).trans ?_
    rw [← ENNReal.ofReal_toReal (hM 0).ne, ← ENNReal.ofReal_mul hθP.le]
    rw [← show ENNReal.ofReal (1/2 : ℝ) = 1/2 by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num]
    apply ENNReal.ofReal_le_ofReal
    have h := (lt_div_iff₀ (show 0 < 4*θP by positivity)).mp (hOrd' θP hθP (le_max_right _ _))
    nlinarith only [h]
  have hp : 0 < p := half_pos hA
  have hReserve : p + A/4 ≤ A := by dsimp only [p]; linarith only [hA]
  have hTree : p + 4 * Real.sqrt ΓP ≤ A := by dsimp only [p, A]; linarith only [hρP, hρ]
  have hv := hFixed i g j hz κ hκ (hcap.trans (min_le_right _ _)) labels hDirs
    Y p A hp hA hReserve hGram hTree hWin (fun m => (hPrice m).trans_lt (hM m)) hSmall
    (nativePositionLocalPairColors (decide (w = 1)))
  obtain ⟨K, hK⟩ := hLip i g j (packet7C3_selectedTopCarrier D).1 hz hζ hd hd'
    κ ρ hκ (hcap.trans (min_le_left _ _)) hρLip labels hDirs U plane hκ'
    (hOrd' θ hθ (le_max_left _ _)) hCmp
  let a := contact (fun L m => (U L m).val)
  let b := contact (fun _ m => (plane m).val)
  have hUpper : Tendsto (fun L : {L : ℝ // 0 < L} => K / ρ^2 * Δ L.val) l (𝓝 0) := by
    simpa only [Function.comp_apply, Δ, l, mul_zero] using
      (hCmp.comp tendsto_comap).const_mul (K / ρ^2)
  have hDiff : Tendsto (fun L => a L - b L) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [tendsto_comap.eventually hK] with L hL
    obtain ⟨hPos, hFinite, hBound⟩ := hL
    let : Fact (0 < T L.val) := ⟨mul_pos ((packet7C3_selectedTopCarrier D).1) L.property⟩
    let : Fact (0 < R*T L.val) := ⟨mul_pos hR Fact.out⟩
    let : Fact (0 < (R/2)*T L.val) := ⟨mul_pos (half_pos hR) Fact.out⟩
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let rows (Y : NativePositionWords labels) := nativePositionShellRowsT_withContacts labels D g j L.val Y
    let mass (m : Fin 2) := nativeJetFamilyMass (new.degree m) (T L.val) κ ρ (R/2) (R/2)
      (new.directions m) (rows (fun n => (U L.val n).val) m - rows (fun n => (plane n).val) m)
    change (∀ m, mass m < ⊤) at hFinite
    change (∑ m, (mass m).toReal) ≤ K * Δ L.val at hBound
    have hAtom : ENNReal.ofReal (ρ^2) * ‖a L - b L‖ₑ ≤ mass 1 :=
      markedPair_contact_enorm_le_shellMass labels D g j w L.val κ ρ
        (fun n => (U L.val n).val) (fun n => (plane n).val)
    have hReal := ENNReal.toReal_mono (hFinite 1).ne hAtom
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), toReal_enorm] at hReal
    have hOne := Finset.single_le_sum (f := fun m => (mass m).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ (1 : Fin 2))
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hρ)).mp
    calc
      ‖a L - b L‖ * ρ^2 = ρ^2 * ‖a L - b L‖ := mul_comm _ _
      _ ≤ (mass 1).toReal := hReal
      _ ≤ ∑ m, (mass m).toReal := hOne
      _ ≤ K * Δ L.val := hBound
      _ = K / ρ^2 * Δ L.val * ρ^2 := by field_simp
  have hb : Tendsto b l (𝓝 v) := hv
  have hContact : Tendsto (contact raw) l (𝓝 v) := by
    simpa only [sub_add_cancel, zero_add, a, b, raw] using hDiff.add hb
  refine ⟨hContact, ?_⟩
  intro x B hB mass N hBudget
  have hCentered := nativePositionColumn_contactMass_tendsto_zero_of_shellBudget
    labels D g w j raw x κ ρ hB hBudget
  exact nativeOutgoingProbe_tendsto_of_centeredContactMass labels D g w j raw x κ ρ hρ hζ v
    hContact hCentered

end TiltedIsing.Impl.Reference.Packet7R1
