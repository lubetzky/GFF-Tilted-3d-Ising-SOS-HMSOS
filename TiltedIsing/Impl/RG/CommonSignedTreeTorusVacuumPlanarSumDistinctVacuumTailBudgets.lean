-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumDistinctVacuumTail
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeBulkBudgets
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumUniformReserve
import Mathlib.Tactic

/-! # Uniform affine vacuum image tails from common ordinary and marked reserves -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer Weak51
open scoped ENNReal

/-- The ordinary and marked numerical reserves determine one prefactor
and rate for the affine tail before choosing the chart, torus and edges.
The displacement condition is automatic for large tori at fixed edges. -/
theorem bulkVacuum_twoSourceImages_of_commonDegreeBudgets
    {κ H lo x q M η : ℝ} (hκ : 0 < κ) (hH : 0 < H) (hlo : 0 < lo)
    (hx : 0 < x) (hq : q < x) (hM : 0 ≤ M) (hη : 0 < η) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
        (V : JetKernel p) (U : SourceWord → Raw), U [] = V.value →
        ∀ {ρ s Cint Cgram Cpoint : ℝ},
        JetKernelTreeShellControl g κ s Cint Cgram →
        (∀ a b : JetLeg × Pt, ‖g.value a b‖ * jetKernelOneStepLineWeight κ s (a.2 - b.2) ≤
          Cpoint * s ^ (1 + (a.1.2.order + b.1.2.order))) →
        0 ≤ Cpoint → 0 < ρ → 4 * Real.sqrt Cgram ≤ ρ → V.FiniteAt κ ρ s →
        (V.normAt κ ρ s).toReal ≤ q →
        η ≤ 1 - 2 * max (Cpoint/Cgram) (Cint/Cgram) * x →
        (∀ u t n α y, ‖U (u.map (fun a => (a.1 + selectedPatchFourierCoord t,a.2))) n α
          (fun j => y j + t)‖ = ‖U u n α y‖) →
        ∀ B : ℕ → ℝ, (∀ n, 0 ≤ B n) →
        Summable (fun n => (8 * Real.sqrt (Cgram*s))^(n+2) * B n) →
        (∑' n, (8 * Real.sqrt (Cgram*s))^(n+2) * B n) ≤ M →
        (∀ r (owner : Fin 2 → Fin (r+1)) (d : SourceRGVacuumColorDatum (r+1))
          (i : Fin (r+1)), i ∈ Finset.univ.image owner → ∀ typ : Fin 2 → Fin 3,
          let child := bulkVacuumRawChild U κ s owner d i typ
          Summable child ∧ (∑' z, child z) ≤ ((d.family.words i).length.factorial : ℝ) * B (d.degree i)) →
        ∀ T : RGTorusShape, rgTorusShapeNorm T ≤ H → lo ≤ (T.scale : ℝ)*s →
        ∀ (e f : CoefficientRgEdge),
        momentumNorm (rgIntegerDisplacement (anchor f - anchor e)) ≤ H⁻¹ * (T.scale : ℝ)/2 →
        let Γ := torusFirstStepModePeriodLattice T
        let word (γ : Γ) : SourceWord := [e,(repeatedSourceImageEquiv Γ f γ).val]
        let row (γ : Γ) (i : BulkVacuumRowIndex 2) := bulkVacuumBBFRow g U (word γ) i
        let coeff (γ : Γ) := connectedScalar g U (word γ)
        let Γ' := {γ : Γ // γ ≠ 0}
        let decay := Real.exp (-c * Real.sqrt ((T.scale : ℝ)*s))
        Summable (fun i : Γ × BulkVacuumRowIndex 2 => ‖row i.1 i.2‖) ∧
        HasSum (fun i : Γ × BulkVacuumRowIndex 2 => row i.1 i.2) (∑' γ, coeff γ) ∧
        Summable (fun γ => ‖coeff γ‖) ∧
        Summable (fun γ : Γ' => ‖coeff γ.val‖) ∧
        (∑' γ : Γ', ‖coeff γ.val‖) ≤ C * decay ∧
        (∑' γ, coeff γ) = connectedScalar g U [e,f] + ∑' γ : Γ', coeff γ.val := by
  let k := κ / Real.sqrt 2
  have hk : 0 < k := div_pos hκ (by positivity)
  let b := H⁻¹
  have hb : 0 < b := inv_pos.mpr hH
  let c := (k/2) * Real.sqrt (b/2)
  have hc : 0 < c := mul_pos (half_pos hk) (Real.sqrt_pos.2 (half_pos hb))
  obtain ⟨C₀,hC₀,hTail⟩ := vacuumPlanar_twoSourceNonprincipalTail_of_weightedMass hk hb hlo
  let t := min 1 ((x-q)/(1+M))
  have ht : 0 < t := lt_min one_pos (div_pos (sub_pos.mpr hq) (by positivity))
  let Z := x * (2 * t⁻¹)^2 / η
  have hZ : 0 < Z := div_pos (mul_pos hx (by positivity)) hη
  refine ⟨Z*C₀,c,mul_pos hZ hC₀,hc,?_⟩
  intro p g V U hUzero ρ s Cint Cgram Cpoint G hpoint hp hρ hρg hV hOrd hMargin hU
    B hB hBS hBM hChild T hT hsize e f hClose
  obtain ⟨A,hA,hAx,hOrdA,hMark⟩ := bulkVacuumDegreeMajorant_of_commonBudgets V hρ G.scale_pos
    hV hOrd B hB ht.le hBS hBM
  have hxt : q + t*M ≤ x := by
    have h := (le_div_iff₀ (by positivity : 0 < 1+M)).mp (min_le_right (1 : ℝ) ((x-q)/(1+M)))
    have h' := (mul_le_mul_of_nonneg_left (show M ≤ 1+M by linarith) ht.le).trans h
    linarith
  have hden := hη.trans_le hMargin
  have hsmall : 2 * max (Cpoint/Cgram) (Cint/Cgram) * x < 1 := by linarith
  let Γ := torusFirstStepModePeriodLattice T
  let lift (γ : Γ) := (repeatedSourceImageEquiv Γ f γ).val
  let δ (γ : Γ) := coefficientRgEdgeTupleDiameter (Fin.cons e (fun _ : Fin 1 => lift γ))
  let row (γ : Γ) (i : BulkVacuumRowIndex 2) := bulkVacuumBBFRow g U [e,lift γ] i
  have hWeighted (γ : Γ) :
      Summable (fun i => Real.exp (k * Real.sqrt (s * δ γ)) * ‖row γ i‖) ∧
      (∑' i, Real.exp (k * Real.sqrt (s * δ γ)) * ‖row γ i‖) ≤ Z := by
    have hword : ([e,lift γ] : SourceWord).get = Fin.cons e (fun _ : Fin 1 => lift γ) := by
      funext j
      fin_cases j <;> rfl
    have h := bulkVacuumBBFRows_repeatedMass_of_markedReserve g V U hUzero G hpoint hp hρ hρg
      hV hU B A hB hA ht (min_le_left _ _) hx.le (hAx.trans hxt) hOrdA hMark e (lift γ) hsmall
      (fun r owner d i hi => hChild r owner d i hi _)
    dsimp only at h
    rw [hword] at h
    refine ⟨h.1,h.2.trans ?_⟩
    apply div_le_div_of_nonneg_left (by positivity) hη hMargin
  have hN : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.property
  have hRead := vacuumPlanar_twoSourceImages_hasSum_of_weightedMass hk hH hlo g U T hT s
    G.scale_pos hsize e f Z hZ.le hWeighted
  have hDecay := hTail g U Γ (physicalTorusPeriodBasis T) (T.scale : ℝ) s hN G.scale_pos hsize
    (physicalTorusPeriodBounds T H hH hT).2 e f Z hZ.le hClose hWeighted
  have hFactor : s * (b * (T.scale : ℝ) / 2) = ((T.scale : ℝ) * s) * (b / 2) := by ring
  have he : -(k/2) * Real.sqrt (s * (b * (T.scale : ℝ) / 2)) =
      -c * Real.sqrt ((T.scale : ℝ) * s) := by
    rw [hFactor, Real.sqrt_mul (mul_nonneg hN.le G.scale_pos.le)]
    unfold c
    ring
  rw [he] at hDecay
  exact ⟨hRead.1,hRead.2.2.1,hRead.2.1,hDecay.1,hDecay.2,hRead.2.2.2⟩

/-- Apply the common bulk-image tail to the actual native cutoff
correction, with the numerical constants selected before the member,
torus and the two edges. The marked input is measured on the
corrected ordered source sectors. Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalNativeUVBulkVacuum_twoSourceImages_of_outerCaps_and_sectorBounds
    {κ H lo x₀ lam sMax M₁ M₂ : ℝ}
    (hκ : 0 < κ) (hH : 0 < H) (hlo : 0 < lo) (hx₀ : 0 < x₀)
    (hsmall : 2 * lam * (40*x₀) ≤ 1/2) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
      (U₀ : SourceWord → Raw)
      (v : ℕ → JetFlowLocalVector) (l : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
      {ρ Ci Cg : ℝ}
      (P : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
        κ (infraredScale O.shell 0) Ci Cg),
    0 < ρ → (2 : ℝ)^(-(1/2 : ℝ)) + 4 * (Real.sqrt Cg/ρ) ≤ 1 →
    V.normAt κ ρ (infraredScale O.shell 0) ≤ ENNReal.ofReal x₀ →
    (Ci/Cg) * x₀ ≤ 1 →
    let D := physicalKernelChart (movingNativeChart O) false
    let W := physicalNativeUVBulkKernel O V
    let u := D.generated W v 0
    let R₀ (w : PosWord) := physicalNativeUVBulkSource O U₀ (w.1 :: w.2)
    let U := D.sourceInput u R₀ l
    let g := D.pair u.1
    let s := infraredScale D.shell 0
    ∀ {Cline CGram Cpt : ℝ},
    JetKernelTreeShellControl g κ s Cline CGram →
    (∀ a b : JetLeg × Pt, ‖g.value a b‖ * jetKernelOneStepLineWeight κ s (a.2 - b.2) ≤
      Cpt * s ^ (1 + (a.1.2.order + b.1.2.order))) →
    0 ≤ Cpt → 8 * Real.sqrt CGram ≤ ρ → s ≤ sMax →
    max (Cpt/CGram) (Cline/CGram) ≤ lam →
    (∀ w t n α y, ‖U (w.map (fun a => (a.1 + selectedPatchFourierCoord t,a.2))) n α
      (fun j => y j + t)‖ = ‖U w n α y‖) →
    (∀ {m : ℕ}, 0 < m → m ≤ 2 → ∀ typ : Fin m → Fin 3,
      Summable (correctionSectorRow U typ κ ρ s) ∧
      (∑' z, correctionSectorRow U typ κ ρ s z) ≤ if m = 1 then M₁ else M₂) →
    ∀ T : RGTorusShape, rgTorusShapeNorm T ≤ H → lo ≤ (T.scale : ℝ)*s →
    ∀ (e f : CoefficientRgEdge),
        momentumNorm (rgIntegerDisplacement (anchor f - anchor e)) ≤ H⁻¹ * (T.scale : ℝ)/2 →
      let Γ := torusFirstStepModePeriodLattice T
      let word (γ : Γ) : SourceWord := [e, (repeatedSourceImageEquiv Γ f γ).val]
      let row (i : Γ × BulkVacuumRowIndex 2) := bulkVacuumBBFRow g U (word i.1) i.2
      let coeff (γ : Γ) := connectedScalar g U (word γ)
      let Γ' := {γ : Γ // γ ≠ 0}
      let decay := Real.exp (-c * Real.sqrt ((T.scale : ℝ)*s))
      Summable (fun i => ‖row i‖) ∧ HasSum row (∑' γ, coeff γ) ∧
      Summable (fun γ => ‖coeff γ‖) ∧
      Summable (fun γ : Γ' => ‖coeff γ.val‖) ∧
      (∑' γ : Γ', ‖coeff γ.val‖) ≤ C * decay ∧
      (∑' γ, coeff γ) = connectedScalar g U [e,f] + ∑' γ : Γ', coeff γ.val := by
  obtain ⟨C,c,hC,hc,hTail⟩ := bulkVacuum_twoSourceImages_of_commonDegreeBudgets
    (x := 40*x₀) (q := 38*x₀) (M := sMax^2 * (3*M₁+9*M₂)) (η := 1/2)
    hκ hH hlo (by positivity) (by linarith) (by positivity) (by norm_num)
  refine ⟨C,c,hC,hc,?_⟩
  intro O V U₀ v l ρ Ci Cg P hρ hreserve hV hCi D W u R₀ U g s Cline CGram Cpt
    G hpoint hCpt hρg hscale hRatio hTranslate hSector T hT hSize e f hClose
  obtain ⟨hW,hNorm,hMargin⟩ :=
    physicalNativeUVBulkVacuum_ordinaryMargin_of_outerCaps hx₀.le hsmall
      O V P hρ hreserve hV hCi Cline CGram Cpt hRatio
  have hUzero : U [] = W.value := congrFun (physicalKernelChart_nativeSourceInput_zero O V U₀ v l) []
  obtain ⟨B,hB,hSumm,hCap,hChild⟩ :=
    bulkVacuumRawChild_commonDegreeBudget_of_sectorBounds U κ hρ G.scale_pos
      G.gram_pos.le hscale hρg hM₁ hM₂ (fun hm hm₂ => hSector hm hm₂)
  exact hTail g W U hUzero G hpoint hCpt hρ
    (by linarith [Real.sqrt_nonneg CGram]) hW hNorm hMargin hTranslate
    B hB hSumm hCap hChild T hT hSize e f hClose

/-- One size threshold puts every displacement of the fixed source
support inside half the uniform period-length lower bound. -/
theorem vacuumPlanar_twoSourceDisplacement_le_halfPeriod_eventually
    (H : ℝ) (hH : 0 < H) (E : Finset CoefficientRgEdge) :
    ∃ N : ℕ, ∀ (T : RGTorusShape), N ≤ T.scale → ∀ e f : E,
      momentumNorm (rgIntegerDisplacement (anchor f.val - anchor e.val)) ≤ H⁻¹ * (T.scale : ℝ)/2 := by
  let d (w : E × E) := momentumNorm (rgIntegerDisplacement (anchor w.2.val - anchor w.1.val))
  let M : ℝ := ∑ w, d w
  obtain ⟨N,hN⟩ := exists_nat_ge (M * (2*H))
  refine ⟨N, fun T hT e f => ?_⟩
  have hn : (N : ℝ) ≤ (T.scale : ℝ) := by exact_mod_cast hT
  have hM : d (e,f) ≤ M := Finset.single_le_sum
    (f := d) (fun w _ => momentumNorm_nonneg _) (Finset.mem_univ (e,f))
  calc
    _ ≤ M := hM
    _ ≤ (T.scale : ℝ) / (2*H) := (le_div_iff₀ (mul_pos (by norm_num) hH)).mpr (hN.trans hn)
    _ = _ := by field_simp [hH.ne'] <;> ring

end TiltedIsing.Impl.RG.Packet3
