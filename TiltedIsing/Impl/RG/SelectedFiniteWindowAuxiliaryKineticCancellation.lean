-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowCommonKineticRead
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAtKinetic
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticSeries
public import TiltedIsing.Impl.RG.SelectedFiniteWindowKineticContacts
import TiltedIsing.Impl.RG.SelectedFiniteWindowSuccessorKinetic
import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedQuarticMesh
import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedHistoryMass
import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedTermVanishing
import all TiltedIsing.Impl.Reference.PositionPlaneOrdinaryContactCharge
import all TiltedIsing.Impl.Reference.PositionQuadraticTaylorContact
import TiltedIsing.Impl.Reference.PositionContactAmplitudeLimit
import TiltedIsing.Impl.Reference.PositionKineticContactDifference
import TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # Cancellation of the signed canonical slope on the auxiliary window -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The signed auxiliary stencil determines the outgoing ratio on its own
window. The restored canonical slope on the common plane words then equals
the kinetic atom in the receiving field units. -/
theorem finiteWindowAuxiliaryPlaneCanonicalContact_eq_kinetic_of_signedCuts
    (w : Window) (g : ℝ) (j : ℕ) (V : SelectedPlaneWords)
    (read : ℝ → (Σ r, FiniteWindowGroupedCutIndex r) → ℂ)
    (E : (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞)
    (hE : (∑' p, E p) ≠ ⊤)
    (hRead : ∀ᶠ B : ℝ in atTop, HasSum (read B) (nativeKineticTestTwo
      (packet7InitialRadius w.D) B (ordinary w g (j+1) B)))
    (hPrice : ∀ᶠ B : ℝ in atTop, ∀ p, ‖read B p‖ₑ ≤ E p) :
    let z' := zAt w g (j+1)
    let lab := nativePositionKineticLabel true 1
    let contact (ζ : ℂ) (p : Σ r, FiniteWindowGroupedCutIndex r) :=
      let K := finiteWindowGroupedCut p.2.1 p.2.2
      let dirs (k : Fin (p.1+1)) := selectedPlaneDirections ∘ (p.2.1 k).2
      nativePositionContactAmplitude
        (K.trim dirs (nativePositionSourceDegree_le 0)) nativePositionTrimGeometryP K.colors ζ
        (finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio w.D j (zAt w g j))
          V p.2) lab
    (∀ p, Tendsto (fun B => read B p) atTop
      (𝓝 (finiteWindowGroupedKineticPlaneRead w.D (zAt w g j) j V p))) →
    (∑' p, contact (1 + z') p) = finiteWindowKineticContacts z' 0 lab := by
  intro z' lab contact hLim
  let Δ : ℂ := (packet7C3Parameters w.D).sqrtDisc
  have hValue := (tendsto_tsum_of_enorm_le_envelope read
    (finiteWindowGroupedKineticPlaneRead w.D (zAt w g j) j V) E hE hPrice hLim).congr'
      (hRead.mono fun _ h => h.tsum_eq)
  have hRatio := finiteWindow_zAt_succ_eq_of_tendsto_kinetic w g j hValue
  change z' = -(∑' p, Δ * (Complex.I * contact 1 p)) / Δ at hRatio
  have hΔ : Δ ≠ 0 := Complex.ofReal_ne_zero.mpr (packet7C3Parameters w.D).sqrtDisc_pos.ne'
  have hRaw : (∑' p, contact 1 p) = Complex.I * z' := by
    simp only [tsum_mul_left] at hRatio
    have hz : z' = -(Complex.I * (∑' p, contact 1 p)) := by
      apply mul_right_cancel₀ hΔ
      rw [show z' * Δ = -(Δ * (Complex.I * (∑' p, contact 1 p))) from (eq_div_iff hΔ).mp hRatio]
      ring
    rw [hz]
    linear_combination (∑' p, contact 1 p) * Complex.I_sq
  have hNorm (p : Σ r, FiniteWindowGroupedCutIndex r) :
      contact (1 + z') p = (1 + z')⁻¹ * contact 1 p := by
    dsimp only [contact]
    rw [nativePositionContactAmplitude_eq_rescale,
      show nativePositionLocalWordLabels.degree 0 lab / 2 = 1 by decide, pow_one]
  simp_rw [hNorm]
  rw [tsum_mul_left, hRaw]
  simp only [lab, nativePositionKineticLabel, finiteWindowKineticContacts, Fin.cases_zero,
    nativePositionLocalPairColors, Matrix.cons_val_zero, and_self, ite_true,
    show (1 : Fin 2) ≠ 0 by decide, ite_false, mul_one]
  ring

/-- The same priced cuts used for the individual auxiliary orders sum to
the full signed kinetic test of the actual successor. -/
theorem rowsAt_auxiliaryKinetic_hasSum_of_cutPrice
    (w : Window) (g κ ρ S : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hS : 0 < S)
    (j : ℕ) (hSize : (2 * Real.pi / packet7InitialRadius w.D) * 2^j ≤ S)
    (B A : ℝ≥0∞) (hBA : B+A < ⊤)
    (v : ∀ y : SectorWord 0, VM y.1 0) (hv : RowsAt w g κ ρ j S hS B A v)
    (hScalar : scalarPart (ordinary w g j S) = 0)
    (hVac : Summable (fun r => ‖scalarPart
      (stepLogCoefficient ((packet7C3Parameters w.D).shellCovariance (packet7InitialRadius w.D)
        S j (zAt w g j)) (substitute (gmt20NativeShellInput (packet7C3Parameters w.D)
          (packet7InitialRadius w.D) S (zAt w g j) (ordinary w g j S))) r)‖))
    (E : (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞) (hE : (∑' p, E p) < ⊤) :
    let read := finiteWindowGroupedKineticTerm ⟨w.D,S,hS,w.M⟩ (zAt w g j) j
      (finiteWindowOrdinaryAsPlaneWords v)
    (∀ p, ‖read p‖ₑ ≤ E p) →
    HasSum read (nativeKineticTestTwo (packet7InitialRadius w.D) S (ordinary w g (j+1) S)) := by
  intro read hPrice
  have hOrders := rowsAt_levelOrder_hasSum_of_cutPrice w g κ ρ S hκ hρ hS j hSize
    B A hBA v hv E hE hPrice
  have hSummable : Summable read :=
    (tsum_enorm_ne_top_iff_summable_norm.mp
      ((ENNReal.tsum_le_tsum hPrice).trans_lt hE).ne).of_norm
  exact (finiteWindowOrdinary_kinetic_hasSum_of_vacuumLog w g S j hScalar hVac).2.sigma_of_hasSum
    hOrders hSummable

/-- The moving auxiliary tables identify each kinetic limit with the
undivided canonical contact of the same plane table. -/
theorem selected_auxiliaryKineticCuts_tendsto_canonicalPlaneContact_of_movingWords
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g L : ℝ)
      (hL : 0 < L) (M j : ℕ) (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      let D := packet7C3SelectedChart P i
      let w : Window := ⟨D,L,hL,M⟩
      let z := zAt w g j
      let Side := {S : ℝ // 0 < S}
      let l : Filter Side := comap Subtype.val atTop
      let R := ((2 : ℝ)^j)⁻¹
      let T (S : Side) := packet7InitialRadius D/2*S.val
      let mass (S : Side) {f : ℕ} (μ : VM f 0) :=
        letI : Fact (0 < R*T S) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
          (mul_pos (packet7InitialRadius_half_pos D) S.property)⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (R*T S) κ (R • x) ∂μ.variation
      let word (Y : SelectedPlaneWords) (q : SelectedScalarInputWord) :=
        Y q.1.val 0 q.2 Fin.elim0
      ‖z‖ < 1/4 →
      ∀ (U : ℝ → SelectedPlaneWords) (V : SelectedPlaneWords) (E : SelectedScalarInputWord → ℝ≥0∞),
      (∀ q, E q < ⊤) →
      (∀ S q, IsFiniteMeasure (word (U S) q).variation) →
      (∀ q, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(word V q).variation) < ⊤) →
      (∀ᶠ S in l, ∀ q, mass S (word (U S.val) q) ≤ E q ∧ mass S (word V q) ≤ E q) →
      (∀ q, Tendsto (fun S => mass S (word (U S.val) q - word V q)) l (𝓝 0)) →
      let read (S : ℝ) (p : Σ r, FiniteWindowGroupedCutIndex r) :=
        if hS : 0 < S then finiteWindowGroupedKineticTerm ⟨D,S,hS,M⟩ z j (U S) p else 0
      ∀ p : Σ r, FiniteWindowGroupedCutIndex r,
        Tendsto (fun S => read S p) atTop (𝓝 (finiteWindowGroupedKineticPlaneRead D z j V p)) := by
  classical
  obtain ⟨κ₀, hκ₀, hMoving⟩ := finiteWindowGroupedOrdinaryKinetic_tendsto_of_movingInput_and_ratio P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g L hL M j κ hκ hκ₀' D w z Side l R T mass word hz U V E hE hFin hPlane hBounds hDiff read p
  let cap : ℝ≥0∞ := ∑ k, E (p.2.1 k)
  have hcap : cap ≠ ⊤ := (ENNReal.sum_lt_top.mpr fun k _ => hE (p.2.1 k)).ne
  have hk (k : Fin (p.1+1)) : E (p.2.1 k) ≤ cap :=
    Finset.single_le_sum (f := fun a : Fin (p.1+1) => E (p.2.1 a))
      (fun _ _ => zero_le) (Finset.mem_univ k)
  have hFree : ‖nativeStepRatio D 0 j‖ ≤ 1/4 := by
    have h : 1 + nativeStepRatio D 0 j = 1 := nativeDivisor_zero_coupling D j
    rw [add_eq_left] at h
    rw [h, norm_zero]
    norm_num
  have hMoving := hMoving i 0 j (fun _ => z) z hz tendsto_const_nhds κ hκ hκ₀' p.2
    (fun S => U S.val) V cap hcap hFree
    (fun S k => hFin S.val (p.2.1 k)) (fun k => hPlane (p.2.1 k))
    (hBounds.mono fun S hS k => ⟨(hS (p.2.1 k)).1.trans (hk k), (hS (p.2.1 k)).2.trans (hk k)⟩)
    (fun k => hDiff (p.2.1 k))
  refine (tendsto_comap'_iff (i := (Subtype.val : Side → ℝ)) ?_).mp (hMoving.congr fun S => ?_)
  · exact (eventually_gt_atTop (0 : ℝ)).mono fun S hS => ⟨⟨S,hS⟩,rfl⟩
  · simp only [Function.comp_apply]
    rw [show read S.val p =
        finiteWindowGroupedKineticTerm ⟨D,S.val,S.property,M⟩ z j (U S.val) p by
          simp only [read, dite_eq_left S.property]]
    exact (finiteWindowGroupedKineticTerm_eq_paired ⟨D,S.val,S.property,M⟩ z j (U S.val) p).symm

/-- On the prepared auxiliary tables, the signed limit at the canonical
local label vanishes after the kinetic subtraction. -/
theorem rowsAt_auxiliaryPlaneCanonicalContact_sub_kinetic_eq_zero_of_cutLimits
    (w : Window) (g κ ρ : ℝ) (j : ℕ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    {t : ℝ≥0∞} (ht : t + t < ⊤)
    (U : ℝ → ∀ y : SectorWord 0, VM y.1 0) (V : SelectedPlaneWords)
    (hRows : ∀ᶠ B : ℝ in atTop, ∃ hB : 0 < B, RowsAt w g κ ρ j B hB t t (U B))
    (hScalar : ∀ᶠ B : ℝ in atTop, scalarPart (ordinary w g j B) = 0)
    (hVac : VacLog w g j)
    (E : (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞) (hE : (∑' p, E p) < ⊤) :
    let read (B : ℝ) (p : Σ r, FiniteWindowGroupedCutIndex r) :=
      if hB : 0 < B then
        finiteWindowGroupedKineticTerm ⟨w.D,B,hB,w.M⟩ (zAt w g j) j
          (finiteWindowOrdinaryAsPlaneWords (U B)) p
      else 0
    let z' := zAt w g (j+1)
    let lab := nativePositionKineticLabel true 1
    let contact (p : Σ r, FiniteWindowGroupedCutIndex r) :=
      let K := finiteWindowGroupedCut p.2.1 p.2.2
      let dirs (k : Fin (p.1+1)) := selectedPlaneDirections ∘ (p.2.1 k).2
      nativePositionContactAmplitude (K.trim dirs (nativePositionSourceDegree_le 0))
        nativePositionTrimGeometryP K.colors (1+z')
        (finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio w.D j (zAt w g j))
          V p.2) lab
    (∀ᶠ B : ℝ in atTop, ∀ p, ‖read B p‖ₑ ≤ E p) →
    (∀ p, Tendsto (fun B => read B p) atTop
      (𝓝 (finiteWindowGroupedKineticPlaneRead w.D (zAt w g j) j V p))) →
    (∑' p, contact p) - finiteWindowKineticContacts z' 0 lab = 0 := by
  intro read z' lab contact hPrice hLim
  have hRead : ∀ᶠ B : ℝ in atTop, HasSum (read B) (nativeKineticTestTwo
      (packet7InitialRadius w.D) B (ordinary w g (j+1) B)) := by
    filter_upwards [hRows, hScalar, hVac, hPrice,
      eventually_ge_atTop ((2 * Real.pi / packet7InitialRadius w.D) * 2^j)]
      with B hRows hScalar hVac hPrice hSize
    obtain ⟨hB, hRows⟩ := hRows
    simp only [read, dite_eq_left hB] at hPrice ⊢
    exact rowsAt_auxiliaryKinetic_hasSum_of_cutPrice w g κ ρ B hκ hρ hB j hSize
      t t ht (U B) hRows hScalar hVac E hE hPrice
  exact sub_eq_zero.mpr
    (finiteWindowAuxiliaryPlaneCanonicalContact_eq_kinetic_of_signedCuts w g j V
      read E hE.ne hRead hPrice hLim)

/-- On neutral plane cuts the ordered contact block, after subtraction
at the actual outgoing window ratio, is supported on the diagonal
quadratic labels and the canonical quartic. -/
theorem finiteWindowAuxiliaryPlaneContact_sub_kinetic_eq_zero_of_noncanonical
    (w : Window) (g : ℝ) (j : ℕ) (V : SelectedPlaneWords) (lab : NativePositionLocalLabel 0) :
    let K (p : Σ r, FiniteWindowGroupedCutIndex r) := finiteWindowGroupedCut p.2.1 p.2.2
    let ν (p : Σ r, FiniteWindowGroupedCutIndex r) :=
      finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio w.D j (zAt w g j)) V p.2
    let z' := zAt w g (j+1)
    let term (p : Σ r, FiniteWindowGroupedCutIndex r) :=
      nativePositionContactAmplitude
        ((K p).trim (fun k => selectedPlaneDirections ∘ (p.2.1 k).2) (nativePositionSourceDegree_le 0))
        nativePositionTrimGeometryP (K p).colors (1+z') (ν p) lab
    (∀ p, PlaneFlavourNeutral w.D (K p).colors ∨ ν p = 0) →
    (∀ (χ : Bool) (axis : Option (Fin 2)),
      lab ≠ .inl (nativePositionLocalPairColors χ, axis.map fun a => (1,a))) →
    lab ≠ .inr nativePositionLocalQuarticColors →
    (∑' p, term p) - finiteWindowKineticContacts z' 0 lab = 0 := by
  intro K ν z' term hNeutral hDiagonal hQuartic
  have hKinetic : finiteWindowKineticContacts z' 0 lab = 0 := by
    rcases lab with ⟨β, _ | ⟨field, axis⟩⟩ | β
    · rfl
    · change (if field = 1 ∧ β = nativePositionLocalPairColors (β 0).1 then _ else 0) = 0
      rw [ite_eq_right]
      rintro ⟨rfl, hβ⟩
      exact hDiagonal (β 0).1 (some axis) (by rw [← hβ]; rfl)
    · rfl
  rw [hKinetic, sub_zero]
  suffices hZero : ∀ p, term p = 0 by simp only [hZero, tsum_zero]
  intro p
  dsimp only [term]
  rcases lab with ⟨β, slope⟩ | β
  · by_cases hβ : PlaneFlavourNeutral w.D β
    · apply quadraticContactAmplitude_eq_zero_of_noncanonical
      rcases nativePositionNeutralQuadraticColors_canonical_or_reversed w.D β hβ with h | h
      · have hField (field : Fin 2) (axis : Fin 2) (hs : slope = some (field, axis)) : field ≠ 1 := by
          rintro rfl
          exact hDiagonal (β 0).1 (some axis) (by rw [← h, hs]; rfl)
        rcases slope with _ | ⟨field, axis⟩
        · exact (hDiagonal (β 0).1 none (by rw [← h]; rfl)).elim
        · have hf : field = 0 := by
            fin_cases field
            · rfl
            · exact (hField _ axis rfl rfl).elim
          exact Or.inr (Or.inl (by simp [nativePositionQuadraticContactDirs, hf]))
      · exact Or.inl h
    · exact quadraticContactAmplitudeP_eq_zero_of_charge _ w.D _ _ _ β slope (hNeutral p) hβ
  · exact finiteWindowQuarticContact_eq_zero_of_noncanonical _ _ _ _ _ β
      (fun h => hQuartic (congrArg Sum.inr h))

/-- The lifted plane table preserves the two flavour charges on
each retained cut at the ratio from the fixed auxiliary window. -/
theorem selected_auxiliaryPlaneCuts_neutral_or_zero_of_weightedWords
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g L : ℝ)
      (hL : 0 < L) (M j : ℕ) (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ V : SelectedPlaneWords,
      let D := packet7C3SelectedChart P i
      let z := zAt ⟨D,L,hL,M⟩ g j
      let R := ((2 : ℝ)^j)⁻¹
      let row (v : SelectedScalarInputWord) := V v.1.val 0 v.2 Fin.elim0
      ‖z‖ ≤ 1/4 →
      (∀ v, PlaneFlavourNeutral D (Prod.fst ∘ v.2) ∨ row v = 0) →
      (∀ v, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(row v).variation) < ⊤) →
      ∀ p : Σ r, FiniteWindowGroupedCutIndex r,
        PlaneFlavourNeutral D (finiteWindowGroupedCut p.2.1 p.2.2).colors ∨
        finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) V p.2 = 0 := by
  classical
  obtain ⟨κ₀, hκ₀, hHistory⟩ := selectedPositionPlaneHistoryAtRatio_integrable P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i g L hL M j κ hκ hκcap V D z R row hz hNeutral hPrice p
  obtain ⟨r, v, S⟩ := p
  let K := finiteWindowGroupedCut v S
  let dirs (k : Fin (r+1)) := selectedPlaneDirections ∘ (v k).2
  change PlaneFlavourNeutral D K.colors ∨
    K.coefficient (nativePositionShellGeometryPAtRatio D j z) 0 dirs (noSource r)
      (fun k => row (v k)) (fun _ => 1) ((r+1 : ℂ)⁻¹) = 0
  by_cases hK : PlaneFlavourNeutral D K.colors
  · exact Or.inl hK
  · right
    rw [← Nat.cast_succ, nativePositionOrdinaryCoefficient_eq_historyRowSum_atRatio]
    by_cases hBlocks : ∀ k, PlaneFlavourNeutral D (Prod.fst ∘ (v k).2)
    · let (k : Fin (r+1)) : Nonempty (Fin (v k).1.val ⊕ Fin 0) :=
        ⟨.inl ⟨0,(v k).1.property.2⟩⟩
      letI (k : Fin (r+1)) : IsFiniteMeasure (row (v k)).variation := ⟨by
        rw [← lintegral_one]
        exact (lintegral_mono fun y => referencePlanar_steinerWeight_one_le κ hκ (R • y))
          |>.trans_lt (hPrice (v k))⟩
      have hFree : ‖nativeStepRatio D 0 j‖ ≤ 1/4 := by
        have h : 1 + nativeStepRatio D 0 j = 1 := nativeDivisor_zero_coupling D j
        rw [add_eq_left] at h
        rw [h, norm_zero]
        norm_num
      have hInt := hHistory i 0 j z hFree hz κ hκ hκcap K dirs
        (fun k t => selectedPlaneDirections_length_le_two ((v k).2 t))
        (fun k => (v k).1.property.2) 0 (fun k => row (v k)) 1 (fun k => hPrice (v k))
      rw [K.planeHistoryRowSumAtRatio_eq_zero_of_not_neutral D z j (hz.trans (by norm_num))
        hBlocks hK 0 dirs (noSource r) (.inl ⟨0,K.degree_pos⟩) (fun k => row (v k)) 1 hInt, smul_zero]
    · obtain ⟨k, hk⟩ := not_forall.mp hBlocks
      rw [planeHistoryRowSumAtRatio_eq_zero_of_exists_zero _ _ _ _ _ _ _ _ _ _ _ _ _ k
        ((hNeutral (v k)).resolve_left hk), smul_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
