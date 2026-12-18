-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCutRead
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedRetainedPrice
public import TiltedIsing.Impl.RG.SelectedFiniteWindowKineticCutPrice
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel
import TiltedIsing.Impl.RG.ReferencePlanarIntegratedHistory

/-! # The undivided kinetic read on the grouped retained cuts -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The kinetic stencil evaluates a grouped ordinary cut at the chosen
period and incoming ratio, before any outgoing field division. -/
@[expose] noncomputable def finiteWindowGroupedKineticTerm
    (w : Window) (z : ℂ) (j : ℕ) (U : SelectedPlaneWords)
    (p : Σ r, FiniteWindowGroupedCutIndex r) : ℂ :=
  let c := packet7InitialRadius w.D
  let T := c/2*w.L
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let K := finiteWindowGroupedCut p.2.1 p.2.2
  let dirs (i : Fin (p.1+1)) := selectedPlaneDirections ∘ (p.2.1 i).2
  let ν := K.coefficient (selectedTorusGeometryAtRatio w.D z j w.L) 0 dirs
    (Fin.elim0 : Fin 0 → Σ _ : Fin (p.1+1), Fin 0)
    (fun i => U (p.2.1 i).1.val 0 (p.2.1 i).2 Fin.elim0) (fun _ => 1) ((p.1+1 : ℂ)⁻¹)
  nativeKineticTestTwo c w.L
    (finiteWindowTransferWord w K.colors (K.directions dirs) Fin.elim0 ν)

private theorem transferKinetic_enorm_le_of_rawPrice
    (w : Window) (j : ℕ) (R κ a : ℝ) (hR : 0 < R) (hR₁ : R ≤ 1) (hκ : 0 < κ) (ha : 0 < a)
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    [Fact (0 < R * (packet7InitialRadius w.D / 2 * w.L))]
    [Fact (0 < (R/2) * (packet7InitialRadius w.D / 2 * w.L))]
    (hFine : Real.pi / (packet7InitialRadius w.D / 2 * w.L) ≤ R/2/2)
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes (packet7InitialRadius w.D) w.L,
        irEquiv (packet7InitialRadius w.D) w.L (⟨n,hn⟩,(1 : ℤˣ)) ∈
          lowShellModes (packet7InitialRadius w.D) w.L j)
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (hf : 0 < f) (he : Even f)
    (β : Fin f → Bool × Bool) (U : VM f 0) [IsFiniteMeasure U.variation] (e : ℝ≥0∞)
    (hMass : nativeJetMass (packet7InitialRadius w.D / 2 * w.L) κ a R R dirs U ≤ e) :
    ‖nativeKineticTestTwo (packet7InitialRadius w.D) w.L
      (finiteWindowTransferWord w β dirs Fin.elim0 U)‖ₑ ≤
      (ENNReal.ofReal (packet7C3Parameters w.D).sqrtDisc *
        (32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) + 96) *
        ENNReal.ofReal ((a^2)⁻¹)) * e := by
  let T := packet7InitialRadius w.D / 2 * w.L
  have hV : (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂U.variation) < ⊤ := by
    letI : Nonempty (Fin f ⊕ Fin 0) := ⟨.inl ⟨0,hf⟩⟩
    obtain ⟨C,_,hC⟩ := referencePlanar_torusSteinerWeight_bounded
      (I := Fin f ⊕ Fin 0) (R*T) κ
    refine (lintegral_mono (fun y => hC (R • y))).trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  let trim := nativePositionTrimOfPositiveAtMostTwo (m := 0) dirs he hf (Nat.zero_le 2)
  have hp : (Fin.elim0 : Fin 0 → ℤ × ℤ) = fun _ => 0 := Subsingleton.elim _ _
  rw [hp, finiteWindowTransferWord_zeroTransfer_eq_paired]
  have h := trim.kinetic_enorm_le_of_reserved_rawPrice w.D w.pos j R κ a hR hR₁ hκ ha
    hFine hMode hf he β U e hV hMass
  simpa only [Complex.ofReal_inv] using h

/-- The common pretrim price of each grouped ordinary cut also bounds
its undivided kinetic stencil. The coefficient of the price contains
the inverse-square degree reserve and is independent of the period. -/
theorem finiteWindowGroupedKineticTerm_enorm_le_of_wordPrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (κ a : ℝ) (j : ℕ)
      (L : ℝ) (hL : 0 < L) (N : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T := c/2*L
      let R := ((2 : ℝ)^j)⁻¹
      letI : Fact (0 < R*T) := ⟨mul_pos (by positivity)
        (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
      0 < κ → κ ≤ κ₀ → ‖z‖ ≤ 1/2 → 1 ≤ R*L → 0 < a →
      Real.pi / T ≤ R/2/2 →
      (∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
        ∃ hn : n ∈ irModes c L, irEquiv c L (⟨n,hn⟩,(1 : ℤˣ)) ∈ lowShellModes c L j) →
      ∀ (U : SelectedPlaneWords) (M : PlaneInputIndex → ℝ≥0∞)
        (p : Σ r, FiniteWindowGroupedCutIndex r),
        (∀ k, let q := finiteWindowAllocatedInputIndex Fin.elim0 Fin.elim0 k (p.2.1 k)
          torusReceivingWordMass T κ j U q ≤ M q ∧ M q < ⊤) →
        ‖finiteWindowGroupedKineticTerm ⟨D,L,hL,N⟩ z j U p‖ₑ ≤
          (ENNReal.ofReal (packet7C3Parameters D).sqrtDisc *
            (32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) + 96) *
            ENNReal.ofReal ((a^2)⁻¹)) *
          finiteWindowGroupedRetainedPrice j a B Γ M Fin.elim0 Fin.elim0 p.2.1 p.2.2 := by
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,H⟩ := selectedFiniteWindowRetainedCut_mass_le_of_variationPrice P
  refine ⟨B,Γ,κ₀,hB,hΓ,hκ₀,?_⟩
  intro i z κ a j L hL N D c T R hκ hcap hz hs ha hFine hMode U M p hU
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  letI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) Fact.out⟩
  let K := finiteWindowGroupedCut p.2.1 p.2.2
  let dirs := fun k : Fin (p.1+1) => selectedPlaneDirections ∘ (p.2.1 k).2
  let ν := K.coefficient (selectedTorusGeometryAtRatio D z j L) 0 dirs
    (Fin.elim0 : Fin 0 → Σ _ : Fin (p.1+1), Fin 0)
    (fun k => U (p.2.1 k).1.val 0 (p.2.1 k).2 Fin.elim0) (fun _ => 1) ((p.1+1 : ℂ)⁻¹)
  let input (k : Fin (p.1+1)) := finiteWindowAllocatedInputIndex Fin.elim0 Fin.elim0 k (p.2.1 k)
  obtain ⟨hν, hMass⟩ := H i z κ j L hL hκ.le hcap hz hs K 0 dirs
    (fun k l => selectedPlaneDirections_length_le_two ((p.2.1 k).2 l))
    (Fin.elim0 : Fin 0 → Σ _ : Fin (p.1+1), Fin 0)
    (fun k => U (p.2.1 k).1.val 0 (p.2.1 k).2 Fin.elim0) ((p.1+1 : ℂ)⁻¹) a ha.le
    (fun k => M (input k)) (fun k => (p.2.1 k).1.property.2)
    (fun k => (hU k).2) (fun k => (hU k).1)
  letI : IsFiniteMeasure ν.variation := hν
  let e := finiteWindowGroupedRetainedPrice j a B Γ M Fin.elim0 Fin.elim0 p.2.1 p.2.2
  have hMass' : nativeJetMass T κ a R R (K.directions dirs) ν ≤ e := hMass
  have hR₁ : R ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  exact transferKinetic_enorm_le_of_rawPrice ⟨D,L,hL,N⟩ j R κ a hR hR₁ hκ ha
    hFine hMode K.degree_pos K.degree_even K.colors ν e hMass'

/-- Once the incoming masked words and the ordinary vacuum logarithm
are reconstructed, the common price justifies summing the actual
undivided kinetic cuts on the auxiliary geometry. -/
theorem finiteWindowOrdinary_kinetic_hasSum_of_groupedKineticPrice
    (w : Window) (g B : ℝ) (j : ℕ) (hB : 0 < B)
    (hSize : (2 * Real.pi / packet7InitialRadius w.D) * 2^j ≤ B)
    (hScalar : scalarPart (ordinary w g j B) = 0)
    (U : SelectedPlaneWords) (hU : ∀ v : SelectedScalarInputWord,
      IsFiniteMeasure (U v.1.val 0 v.2 Fin.elim0).variation)
    (E : (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞) (hE : (∑' p, E p) ≠ ⊤) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let aux : Window := ⟨w.D,B,hB,w.M⟩
    let z := zAt w g j
    let Q := nativeReceivingLowModeProjection c B j
    let X := gmt20NativeShellInput P c B z (ordinary w g j B)
    let Y (v : SelectedScalarInputWord) :=
      finiteWindowTransferWord aux (Prod.fst ∘ v.2) (selectedPlaneDirections ∘ v.2) Fin.elim0
        (U v.1.val 0 v.2 Fin.elim0)
    (∀ u, HasSum (fun v => (basis _).coord u (Q (Y v))) ((basis _).coord u (Q X))) →
    Summable (fun r => ‖scalarPart (stepLogCoefficient (P.shellCovariance c B j z)
      (substitute X) r)‖) →
    (∀ p, ‖finiteWindowGroupedKineticTerm aux z j U p‖ₑ ≤ E p) →
    HasSum (finiteWindowGroupedKineticTerm aux z j U)
      (nativeKineticTestTwo c B (ordinary w g (j+1) B)) := by
  intro c P aux z Q X Y hRead hVac hBound
  have hMass : (∑' p, ‖finiteWindowGroupedKineticTerm aux z j U p‖ₑ) ≠ ⊤ :=
    ne_top_of_le_ne_top hE (ENNReal.tsum_le_tsum hBound)
  have hSum := Summable.of_enorm hMass
  exact finiteWindowOrdinary_kinetic_hasSum_of_auxiliaryGroupedCuts w g B j hB hSize
    hScalar U hU hRead hVac hSum

/-- On the actual auxiliary ordinary run, the common kinetic-cut price
passes the signed retained-cut limits to the full undivided stencil. -/
theorem finiteWindowOrdinary_kinetic_tendsto_of_groupedKineticPrice
    (w : Window) (g : ℝ) (j : ℕ)
    (U : {B : ℝ // 0 < B} → SelectedPlaneWords)
    (v : (Σ r, FiniteWindowGroupedCutIndex r) → ℂ)
    (E : (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞) (hE : (∑' p, E p) ≠ ⊤) :
    let Side := {B : ℝ // 0 < B}
    let l : Filter Side := comap Subtype.val atTop
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let aux (B : Side) : Window := ⟨w.D,B.val,B.property,w.M⟩
    let X (B : Side) := gmt20NativeShellInput P c B.val z (ordinary w g j B.val)
    let Q (B : Side) := nativeReceivingLowModeProjection c B.val j
    let Y (B : Side) (p : SelectedScalarInputWord) :=
      finiteWindowTransferWord (aux B) (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2) Fin.elim0
        (U B p.1.val 0 p.2 Fin.elim0)
    let row (B : Side) := finiteWindowGroupedKineticTerm (aux B) z j (U B)
    (∀ᶠ B in l, scalarPart (ordinary w g j B.val) = 0 ∧
      (∀ p : SelectedScalarInputWord, IsFiniteMeasure (U B p.1.val 0 p.2 Fin.elim0).variation) ∧
      Summable (fun r => ‖scalarPart (stepLogCoefficient (P.shellCovariance c B.val j z)
        (substitute (X B)) r)‖) ∧
      (∀ u, HasSum (fun p => (basis _).coord u (Q B (Y B p))) ((basis _).coord u (Q B (X B))))) →
    (∀ᶠ B in l, ∀ p, ‖row B p‖ₑ ≤ E p) →
    (∀ p, Tendsto (fun B => row B p) l (𝓝 (v p))) →
    Tendsto (fun B : ℝ => nativeKineticTestTwo c B (ordinary w g (j+1) B))
      atTop (𝓝 (∑' p, v p)) := by
  intro Side l c P z aux X Q Y row hData hBound hLim
  have hSize : ∀ᶠ B in l, (2 * Real.pi / c) * 2^j ≤ B.val :=
    tendsto_comap.eventually_ge_atTop _
  have hEq : ∀ᶠ B in l, (∑' p, row B p) =
      nativeKineticTestTwo c B.val (ordinary w g (j+1) B.val) := by
    filter_upwards [hSize,hData,hBound] with B hSizeB hB hE'
    exact (finiteWindowOrdinary_kinetic_hasSum_of_groupedKineticPrice w g B.val j B.property
      hSizeB hB.1 (U B) hB.2.1 E hE hB.2.2.2 hB.2.2.1 hE').tsum_eq
  have hMap : Set.range (Subtype.val : Side → ℝ) ∈ (atTop : Filter ℝ) :=
    (eventually_gt_atTop (0 : ℝ)).mono fun B hB => ⟨⟨B,hB⟩,rfl⟩
  apply (tendsto_comap'_iff hMap).mp
  exact (tendsto_tsum_of_enorm_le_envelope row v E hE hBound hLim).congr' hEq

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
