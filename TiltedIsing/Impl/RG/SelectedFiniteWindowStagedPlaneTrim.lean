-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPlanePretrimPrice
public import TiltedIsing.Impl.Reference.PositionPlaneTrimFamily
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedTrim
import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedUnaryEnvelope

/-! # Normalized plane Taylor mass at the reserved field weight -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Keep the effective field price of the outgoing normalization in the
incoming plane mass. This lets the contracted cuts pay their degree
reserve before summing the outgoing Taylor branches. -/
theorem nativePositionTrimFamily_plane_mass_le_of_pretrimWeight
    {I : Type*} {f : I → ℕ} {m : ℕ} {dirs : ∀ i, Fin (f i) → List (Fin 2)}
    (trim : ∀ i, NativePositionTrim (f i) m (dirs i)) (hf : ∀ i, 0 < f i)
    (hEven : ∀ i, Even (f i)) (κ ρ r : ℝ) (hκ : 0 < κ) (hρ : 0 ≤ ρ) (hr : 0 < r)
    (ζ : ℂ) (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hU : ∀ i, IsFiniteMeasure (U i).variation) :
    let a := ρ * Real.sqrt (‖ζ⁻¹‖/2)
    nativeJetPlaneFamilyMass (fun b : NativePositionTrimFamilyLabel trim => f b.1)
      κ ρ (r/2) (r/2) (fun b => (trim b.1).directions b.2)
      (nativePositionTrimFamily trim nativePositionTrimGeometryP ζ U) ≤
        (32 * ENNReal.ofReal (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)) *
          nativeJetPlaneFamilyMass f κ a r r dirs U := by
  intro a
  have hPre := planePretrim_family_mass_le f hEven dirs κ ρ r hρ hr ζ⁻¹ U
  have hExpand :
      ENNReal.ofReal (4/r^2 * r^m) *
        (∑' i, ENNReal.ofReal ((a * Real.sqrt r)^(f i) * r^(ordinaryJetOrder (dirs i))) *
          ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂(U i).variation) =
        4 * nativeJetPlaneFamilyMass f κ a r r dirs U := by
    unfold nativeJetPlaneFamilyMass
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro i
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    congr 2
    rw [mul_pow, pow_add]
    ring
  have hTrim := nativePositionTrimFamily_plane_mass_le trim hf κ ρ r hκ hρ hr ζ U hU
  refine hTrim.trans ((mul_le_mul' le_rfl (hPre.trans_eq hExpand)).trans_eq ?_)
  rw [show (32 : ℝ≥0∞) = 8*4 by norm_num]
  ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- Proper unary and connected plane cuts pay the degree reserve and the
quadratic connected price before the Taylor trim. The pairless singleton
is excluded so its linear carry can use the irrelevant contraction. -/
theorem finiteWindowGroupedContractedPlaneTrim_mass_le_of_wordPrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, ∃ C : ℝ≥0∞, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ C < ⊤ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z ζ : ℂ) (j : ℕ) (κ ρ : ℝ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        let a := ρ * Real.sqrt (‖ζ⁻¹‖/2)
        0 < κ → κ ≤ κ₀ → 16 * Real.sqrt Γ ≤ ρ → ‖z‖ < 1/4 →
        ζ ≠ 0 → ‖ζ⁻¹‖ ≤ 201/200 →
        ∀ (U : SelectedPlaneWords) (M : PlaneInputIndex → ℝ≥0∞),
          let x := ∑' q, envelopeActivity ρ 1 j M q
          let t := ENNReal.ofReal (2*(B/Γ))
          let I := Σ r, FiniteWindowGroupedCutIndex r
          let K (k : I) := finiteWindowGroupedCut k.2.1 k.2.2
          let trim (k : I) := (K k).trim (fun l => selectedPlaneDirections ∘ (k.2.1 l).2)
            (nativePositionSourceDegree_le 0)
          let ν (k : I) := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) U k.2
          let J := {k : I // k.1 ≠ 0 ∨ 0 < (K k).pairs}
          let trimJ (k : J) := trim k.val
          (∀ q, M q < ⊤) →
          (∀ (r : ℕ) (p : FiniteWindowGroupedCutIndex r) k,
            (∫⁻ y, referencePlanar_steinerWeight κ (R • y)
              ∂(U (p.1 k).1.val 0 (p.1 k).2 Fin.elim0).variation) ≤
                M (finiteWindowAllocatedInputIndex Fin.elim0 Fin.elim0 k (p.1 k))) →
          t*(2*x) ≤ (2 : ℝ≥0∞)⁻¹ →
          nativeJetPlaneFamilyMass (fun k : NativePositionTrimFamilyLabel trimJ => (K k.1.val).degree)
            κ ρ (R/2) (R/2) (fun k => (trimJ k.1).directions k.2)
            (nativePositionTrimFamily trimJ nativePositionTrimGeometryP ζ (fun k => ν k.val)) ≤
            (32 * ENNReal.ofReal (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)) *
              (ENNReal.ofReal (16*Γ/ρ^2)*x + C*t*(2*x)^2) := by
  classical
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,hCut⟩ := finiteWindowGroupedOrdinaryCut_planeLabelMass_le_of_wordPrice P
  obtain ⟨C,hC,hSeries⟩ := finiteWindowGroupedRetainedPrice_series_le
  refine ⟨B,Γ,κ₀,C,hB,hΓ,hκ₀,hC,?_⟩
  intro i z ζ j κ ρ D R a hκ hκcap hρΓ hz hζ hDiv U M x t I K trim ν J trimJ hM hWord hSmall
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hρ : 0 < ρ := (mul_pos (by norm_num : (0 : ℝ) < 16)
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ))).trans_le hρΓ
  have ha : 0 < a := mul_pos hρ (Real.sqrt_pos.mpr (half_pos (norm_pos_iff.mpr (inv_ne_zero hζ))))
  have hEffective : a ≤ 3*ρ/4 := by
    have h : Real.sqrt (‖ζ⁻¹‖/2) ≤ 3/4 := (Real.sqrt_le_left (by norm_num)).2 (by linarith)
    dsimp only [a]
    linarith [mul_le_mul_of_nonneg_left h hρ.le]
  have hGram : Γ ≤ (ρ/4)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hΓ)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg Γ) (by linarith) _
  let price (k : I) := finiteWindowGroupedRetainedPrice j a B Γ M Fin.elim0 Fin.elim0 k.2.1 k.2.2
  let good (k : I) := k.1 ≠ 0 ∨ 0 < (K k).pairs
  let e (k : I) := if good k then price k else 0
  have hPrice : (∑' k, e k) ≤ ENNReal.ofReal (16*Γ/ρ^2)*x + C*t*(2*x)^2 := by
    have hUnary := finiteWindowGroupedRetainedPrice_properUnary_sourceWeight_le
      (Nat.zero_le 2) j a ρ B Γ 1 ha.le hρ (zero_le_one.trans hΓ) zero_le_one
      (by linarith) hGram M Fin.elim0 Fin.elim0
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, ENNReal.ofReal_one, one_mul, mul_one] at hUnary
    have hSmall' : t * (∑' q, 2 * envelopeActivity ρ 1 j M q) ≤ (2 : ℝ≥0∞)⁻¹ := by
      rwa [ENNReal.tsum_mul_left]
    have hConn := hSeries (Nat.zero_le 2) j a ρ B Γ 1 ha.le hB.le hΓ zero_le_one
      (by linarith) M Fin.elim0 hSmall'
    have hAlloc (n : ℕ) (F : (Fin 0 → Fin (n+2)) → ℝ≥0∞) : (∑' b, F b) = F Fin.elim0 := by
      letI : Unique (Fin 0 → Fin (n+2)) := ⟨⟨Fin.elim0⟩, fun _ => Subsingleton.elim _ _⟩
      exact (tsum_fintype F).trans (Fintype.sum_unique F)
    simp only [pow_zero, one_mul, hAlloc, ENNReal.tsum_mul_left] at hConn
    rw [ENNReal.tsum_sigma' e, tsum_eq_zero_add' ENNReal.summable]
    simp only [e, good, K, price, ne_eq, not_true_eq_false, false_or,
      Nat.succ_ne_zero, not_false_eq_true, true_or, ite_true]
    refine add_le_add hUnary ?_
    change (∑' n : ℕ, ∑' k : FiniteWindowGroupedCutIndex (n+1),
      finiteWindowGroupedRetainedPrice j a B Γ M Fin.elim0 Fin.elim0 k.1 k.2) ≤ C*t*(2*x)^2
    simp_rw [ENNReal.tsum_sigma']
    exact hConn
  let dirs (k : I) := (K k).directions (fun l => selectedPlaneDirections ∘ (k.2.1 l).2)
  have hPoint (k : I) : nativePositionPlaneLabelMass κ a R (dirs k) (ν k) ≤ price k :=
    hCut i z κ a j hκ.le hκcap hz ha U M hM hWord k
  have hFin (k : J) : IsFiniteMeasure (ν k.val).variation := by
    have hp : price k.val < ⊤ := by
      unfold price finiteWindowGroupedRetainedPrice finiteWindowRetainedCutPrice
      apply ENNReal.mul_lt_top
      · apply ENNReal.mul_lt_top
        · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.prod_lt_top (fun _ _ => hM _))
        · finiteness
      · unfold finiteWindowRetainedCutFactor
        finiteness
    have h := (hPoint k.val).trans_lt hp
    unfold nativePositionPlaneLabelMass at h
    have hMoment := ENNReal.lt_top_of_mul_ne_top_right h.ne
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    letI : Nonempty (Slots (K k.val).degree 0) := ⟨.inl ⟨0,(K k.val).degree_pos⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun y => referencePlanar_steinerWeight_one_le κ hκ.le (R • y)).trans_lt hMoment
  refine (nativePositionTrimFamily_plane_mass_le_of_pretrimWeight trimJ
    (fun k => (K k.val).degree_pos) (fun k => (K k.val).degree_even) κ ρ R hκ hρ.le hR ζ
    (fun k => ν k.val) hFin).trans ?_
  apply mul_le_mul' le_rfl
  refine (ENNReal.tsum_le_tsum (fun k : J => hPoint k.val)).trans ?_
  exact (tsum_subtype {k : I | good k} price).le.trans (by
    simpa only [Set.indicator_apply, Set.mem_setOf_eq, e] using hPrice)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
