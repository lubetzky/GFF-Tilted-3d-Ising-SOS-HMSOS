-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneShellRatio
import TiltedIsing.Impl.Reference.PositionPlaneConnectedBudget
import TiltedIsing.Impl.Reference.PositionPlaneUnaryBudget
import TiltedIsing.Impl.Reference.PositionShellMassLimit
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedSeries
import Mathlib.Tactic

/-! # Plane shell ratio comparison with its actual Wick envelopes -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- For each frozen ordinary input, the full plane shell compares in mass
when its incoming ratio, reciprocal outgoing divisor and finite local
coefficients converge to one another. -/
theorem selectedPositionPlaneOrdinaryShell_tendsto_of_ratio_comparison
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ)
      {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
      (contacts : NativePositionWordLabels C) (V : NativePositionWords labels)
      [Fintype (C 0)] (κ ρ A : ℝ), 0 < κ → κ ≤ κ₀ → 0 ≤ ρ → 0 < A →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let e (n : Fin 2) (a : I n) :=
        ENNReal.ofReal (A^(labels.degree n a) * (Real.sqrt R)^(labels.degree n a) *
          R^(ordinaryJetOrder (labels.directions n a) + n.val) / R^2) *
        ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V n a).variation
      Γ ≤ (A/4)^2 →
      nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0) (V 0) < ⊤ →
      (∀ n a k, (labels.directions n a k).length ≤ 2) →
      (∀ n a, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V n a).variation) < ⊤) →
      (∑' a, e 0 a) < ⊤ → ENNReal.ofReal θ * (∑' a, e 0 a) ≤ 1/2 →
      ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
        (g g' : ι → ℂ) (a a' : ι → ∀ n, C n → ℂ),
      (∀ L, ‖nativeStepRatio D (g L) j‖ ≤ 1/2) →
      (∀ L, ‖nativeStepRatio D (g' L) j‖ ≤ 1/2) →
      (∀ L, ‖(nativeDivisor D (g L) (j+1))⁻¹‖ ≤ 2) →
      (∀ L, ‖(nativeDivisor D (g' L) (j+1))⁻¹‖ ≤ 2) →
      Tendsto (fun L => ‖nativeStepRatio D (g L) j - nativeStepRatio D (g' L) j‖) l (𝓝 0) →
      Tendsto (fun L => ‖(nativeDivisor D (g L) (j+1))⁻¹ -
        (nativeDivisor D (g' L) (j+1))⁻¹‖) l (𝓝 0) →
      (∀ L, let z := ‖(nativeDivisor D (g L) (j+1))⁻¹‖
        ρ * Real.sqrt (z/2) + A/4 ≤ A ∧ ρ * Real.sqrt (z/2) + 4 * Real.sqrt Γ ≤ A) →
      (∀ L, let z := ‖(nativeDivisor D (g' L) (j+1))⁻¹‖
        ρ * Real.sqrt (z/2) + A/4 ≤ A ∧ ρ * Real.sqrt (z/2) + 4 * Real.sqrt Γ ≤ A) →
      (∀ lab, Tendsto (fun L => a L 0 lab - a' L 0 lab) l (𝓝 0)) →
      Tendsto (fun L : ι =>
        let out := nativePositionShellWordLabels labels contacts
        nativeJetPlaneFamilyMass (out.degree 0) κ ρ (R/2) (R/2) (out.directions 0)
          (nativePositionShellRowsP labels contacts D (g L) j V (a L) 0 -
            nativePositionShellRowsP labels contacts D (g' L) j V (a' L) 0)) l (𝓝 0) := by
  obtain ⟨κC, hκC, hCmp⟩ := selectedPositionPlaneOrdinaryShell_tendsto_of_ratio_comparison_and_envelopes P
  obtain ⟨θ, Γw, κw, hθ, hΓw, hκw, hw⟩ :=
    selectedPositionPlaneConnectedTuple_geometricMass_of_inputMass P
  obtain ⟨Γu, κu, hΓu, hκu, hu⟩ :=
    selectedPositionPlaneProperUnary_trimmedMass_at_degreeReserve_of_inputMass P
  refine ⟨θ, max Γw Γu, min κC (min κw κu), hθ,
    hΓw.trans (le_max_left _ _), lt_min hκC (lt_min hκw hκu), ?_⟩
  intro i j I C labels contacts V _ κ ρ A hκ hCap hρ hA D R e
    hGram hPlaneMass hDirs hMass he hsmall ι l _ _ g g' a a' hz hz' hDiv hDiv' hRatio
    hInv hG hG' hContacts
  let m : Fin 2 := 0
  let out := nativePositionShellWordLabels labels contacts
  let CP := 1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2
  let Cu := ENNReal.ofReal (512*Γu/A^2*CP)
  let Cw := 32 * ENNReal.ofReal CP
  let N (r : ℕ) (p : NativePositionShellTuple I m r) :=
    (if r = 0 then Cu else Cw * (ENNReal.ofReal θ)^r) *
      ∏ k, e (nativePositionTupleSector m k) (p k)
  have hN : (∑' r, ∑' p, N r p) < ⊤ :=
    nativePositionWickEnvelope_tsum_lt_top m e _ _ _ ENNReal.ofReal_lt_top
      (by dsimp [Cu]; finiteness) (by dsimp [Cw]; finiteness) he he hsmall
  have hDouble : (∑' r, ∑' p, (N r p + N r p)) < ⊤ := by
    simp_rw [ENNReal.tsum_add]
    exact ENNReal.add_lt_top.mpr ⟨hN, hN⟩
  let price (x : (∀ n, C n → ℂ)) (g : ℂ) (lab : NativePositionShellLabel labels (C := C) 0) :=
    nativeJetPlaneFamilyMass (fun _ : Unit => out.degree 0 lab) κ ρ (R/2) (R/2)
      (fun _ => out.directions 0 lab) (fun _ => nativePositionShellRowsP labels contacts D g j V x 0 lab)
  have hSingle (g : ℂ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
      (x : ∀ n, C n → ℂ) (hGuard :
        let z := ‖(nativeDivisor D g (j+1))⁻¹‖
        ρ * Real.sqrt (z/2) + A/4 ≤ A ∧
        ρ * Real.sqrt (z/2) + 4 * Real.sqrt (max Γw Γu) ≤ A)
      (r : ℕ) (p : NativePositionShellTuple I 0 r) :
      (∑' b : NativePositionWickBranch labels 0 p, price x g (.wick r p b.1.val b.1.property b.2)) ≤
        N r p := by
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let d (n : Fin 2) := if n = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
    have hOrd : m = 0 := rfl
    let ζ := if m = 0 then nativeDivisor D g (j+1) else 1
    let MP := nativePositionShellRowsP labels contacts D g j V x
    let price (a : NativePositionShellLabel labels (C := C) m) :=
      nativeJetPlaneFamilyMass (fun _ : Unit => out.degree m a) κ ρ (R/2) (R/2)
        (fun _ => out.directions m a) (fun _ => MP m a)
    change (∑' b : NativePositionWickBranch labels m p, price (.wick r p b.1.val b.1.property b.2)) ≤ _
    have hFin (n : Fin 2) (a : I n) : IsFiniteMeasure (V n a).variation := by
      let : Nonempty (Fin (labels.degree n a) ⊕ Fin n.val) := ⟨.inl ⟨0, labels.positive n a⟩⟩
      constructor
      rw [← lintegral_one]
      exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le (R • x)).trans_lt
        (hMass n a)
    cases r with
    | zero =>
      let h := p 0
      let Input := Σ f : ℕ, Σ src : ℕ,
        (Fin f → Bool × Bool) × (Fin f → List (Fin 2)) ×
        VectorMeasure ((Fin f ⊕ Fin src) → ℝ × ℝ) ℂ × ℂ
      let packed (k : Fin 1) : Input :=
        let n := nativePositionTupleSector m k
        ⟨labels.degree n (p k), n.val, labels.colors n (p k), labels.directions n (p k),
          V n (p k), d n⟩
      let single : Input :=
        ⟨labels.degree m h, m.val, labels.colors m h, labels.directions m h, V m h, d m⟩
      have hPacked : packed = fun _ => single := by
        funext k
        rw [show k = 0 from Subsingleton.elim _ _]
        rfl
      let priced (w : Fin 1 → Input) : ℝ≥0∞ :=
        let f k := (w k).1
        let src k := (w k).2.1
        let β k := (w k).2.2.1
        let dirs k := (w k).2.2.2.1
        let X k := (w k).2.2.2.2.1
        let scale k := (w k).2.2.2.2.2
        if hs : src 0 ≤ 1 then
          let keep (k : Fin (src 0)) : Σ i, Fin (src i) := ⟨0,k⟩
          let trim (K : {K : NativePositionRetainedSubset f β // 0 < K.pairs}) := K.val.trim dirs hs
          nativeJetPlaneFamilyMass (fun b : NativePositionTrimFamilyLabel trim => b.1.val.degree)
            κ ρ (R/2) (R/2) (fun b => (trim b.1).directions b.2)
            (fun b => b.1.val.trimmedCoefficient (nativePositionShellGeometryP D g j) nativePositionTrimGeometryP
                0 dirs keep hs X scale 1 ζ b.2)
        else 0
      letI : IsFiniteMeasure (V m h).variation := hFin m h
      have hU := hu i g j hz κ hκ (hCap.trans ((min_le_right _ _).trans (min_le_right _ _)))
        (labels.even m h) (labels.positive m h) (nativePositionSourceDegree_le m)
        (labels.colors m h) (labels.directions m h) (hDirs m h)
        (V m h) (d m) ζ ρ A hρ hA hGuard.1 ((le_max_right Γw Γu).trans hGram) (hMass m h)
      have hOne : priced (fun _ => single) ≤ Cu * e m h := by
        simp only [d, ite_eq_left hOrd, one_pow, one_smul] at hU
        simp only [priced, single, dite_eq_left (nativePositionSourceDegree_le m), d, ite_eq_left hOrd, e, Cu, CP]
        exact hU
      have hEq : priced packed = ∑' b : NativePositionWickBranch labels m p,
          price (.wick 0 p b.1.val b.1.property b.2) := by
        have hFactor : (if m = 0 then ((0+1 : ℕ) : ℂ)⁻¹ else 1) = 1 := by simp
        have hRoot : (nativePositionTupleSector (r := 0) m 0).val ≤ 1 :=
          nativePositionSourceDegree_le m
        simp only [priced, packed, dite_eq_left hRoot, nativeJetPlaneFamilyMass,
          price, out, MP, nativePositionShellRowsP,
          nativePositionShellCoefficients, nativePositionPlaneOutputDivisor_eq,
          nativePositionShellWordLabels, hFactor,
          tsum_fintype (f := fun _ : Unit => _), Fintype.sum_unique]
        rfl
      rw [← hEq, hPacked]
      change priced (fun _ => single) ≤ Cu * ∏ k : Fin 1, e (nativePositionTupleSector m k) (p k)
      rw [Fin.prod_univ_one]
      exact hOne
    | succ r =>
      let f (k : Fin (r+1+1)) := labels.degree _ (p k)
      let β (k : Fin (r+1+1)) := labels.colors _ (p k)
      let dirs (k : Fin (r+1+1)) := labels.directions _ (p k)
      let src (k : Fin (r+1+1)) := (nativePositionTupleSector m k).val
      let keep : Fin m.val ≃ Σ k, Fin (src k) :=
        Equiv.ofBijective _ (nativePositionTupleSource_bijective m (r+1))
      let factor : ℂ := if m = 0 then ((r+1+1 : ℕ) : ℂ)⁻¹ else 1
      letI (k : Fin (r+1+1)) : IsFiniteMeasure (V _ (p k)).variation := hFin _ _
      have hRsv : ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4 * Real.sqrt Γw ≤ A := by
        unfold ζ
        rw [ite_eq_left hOrd]
        exact (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left Γw Γu)) (by norm_num))).trans hGuard.2
      have hB := hw i g j hz κ hκ (hCap.trans ((min_le_right _ _).trans (min_le_left _ _)))
        β (Nat.succ_pos r) (nativePositionSourceDegree_le m) 0 dirs
        (fun k => hDirs _ (p k))
        (fun k => ⟨.inl ⟨0, labels.positive _ (p k)⟩⟩) keep (fun k => V _ (p k))
        (fun k => d (nativePositionTupleSector m k)) factor ζ ρ A hρ hRsv (fun k => hMass _ (p k))
      have hFactor : ‖factor‖ₑ ≤ 1 := by
        by_cases hm : m = 0
        · rw [← ofReal_norm, ← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          simp only [factor, hm, ite_true, norm_inv, Complex.norm_natCast]
          apply inv_le_one_of_one_le₀
          exact_mod_cast Nat.succ_le_succ (Nat.zero_le (r+1))
        · simp [factor, hm]
      have hZero (k : Fin (r+1+1)) : nativePositionTupleSector m k = 0 := by
        cases k using Fin.cases <;> rfl
      let trim (K : NativePositionRetainedSubset f β) := K.trim dirs (nativePositionSourceDegree_le m)
      let wf (l : NativePositionTrimFamilyLabel trim) :=
        nativeJetPlaneFamilyMass (fun _ : Unit => l.1.degree) κ ρ (R/2) (R/2)
          (fun _ => (trim l.1).directions l.2)
          (fun _ => l.1.trimmedCoefficient (nativePositionShellGeometryP D g j) nativePositionTrimGeometryP
              0 dirs keep (nativePositionSourceDegree_le m) (fun k => V _ (p k))
              (fun k => d (nativePositionTupleSector m k)) factor ζ l.2)
      have hEq : (∑' b : NativePositionWickBranch labels m p, price (.wick (r+1) p b.1.val b.1.property b.2)) =
          ∑' (b : NativePositionWickBranch labels m p), wf ⟨b.1.val, b.2⟩ := by
        apply tsum_congr
        intro b
        simp only [price, wf, out, MP, nativePositionShellRowsP,
          nativePositionShellCoefficients, nativePositionShellWordLabels, nativePositionPlaneOutputDivisor_eq,
          tsum_fintype (f := fun _ : Unit => _), Fintype.sum_unique]
        rfl
      have hWf : (∑' l, wf l) ≤ Cw * ‖factor‖ₑ * ENNReal.ofReal θ^(r+1) *
          ∏ k, e (nativePositionTupleSector m k) (p k) := by
        simp only [d, hZero, ite_true, one_pow, one_smul] at hB
        simpa only [wf, d, hZero, ite_true, nativeJetPlaneFamilyMass, tsum_fintype (f := fun _ : Unit => _),
          Fintype.sum_unique] using hB
      rw [hEq]
      refine (nativePositionWickBranch_tsum_le labels m p wf).trans (hWf.trans ?_)
      simp only [N, Nat.succ_ne_zero, ite_false]
      simpa only [mul_one] using mul_le_mul'
        (mul_le_mul' (mul_le_mul' (show Cw ≤ Cw from le_rfl) hFactor) le_rfl)
        (show (∏ k, e (nativePositionTupleSector m k) (p k)) ≤ _ from le_rfl)

  have h := hCmp i j labels contacts V κ ρ hκ (hCap.trans (min_le_left _ _)) hρ
    hPlaneMass hDirs hMass g g' a a' hz hz' hDiv hDiv' hRatio hInv hContacts
    (fun r p => N r p + N r p) hDouble
    (Eventually.of_forall fun L r p => by
      refine (ENNReal.tsum_le_tsum (g := fun (b : NativePositionWickBranch labels 0 p) =>
        price (a L) (g L) (.wick r p b.1.val b.1.property b.2) +
          price (a' L) (g' L) (.wick r p b.1.val b.1.property b.2)) fun b => ?_).trans ?_
      · have hb := nativeJetPlaneFamilyMass_sub_le (fun _ : Unit => out.degree 0
          (.wick r p b.1.val b.1.property b.2)) κ ρ (R/2) (R/2)
          (fun _ => out.directions 0 (.wick r p b.1.val b.1.property b.2))
          (fun _ => nativePositionShellRowsP labels contacts D (g L) j V (a L) 0
            (.wick r p b.1.val b.1.property b.2))
          (fun _ => 0)
          (fun _ => nativePositionShellRowsP labels contacts D (g' L) j V (a' L) 0
            (.wick r p b.1.val b.1.property b.2))
        simpa only [price, nativeJetPlaneFamilyMass, Pi.sub_apply, sub_zero, zero_sub,
          VectorMeasure.variation_neg] using hb
      · rw [ENNReal.tsum_add]
        exact add_le_add (hSingle (g L) (hz L) (a L) (hG L) r p)
          (hSingle (g' L) (hz' L) (a' L) (hG' L) r p))
  simp only [nativeJetPlaneFamilyMass, tsum_fintype (f := fun _ : Unit => _), Fintype.sum_unique] at h
  exact h

end TiltedIsing.Impl.Reference.Packet7R1
